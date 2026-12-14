import Shark.RawEpoch
import Shark.DealerEpoch
import Shark.EpochBound
import Shark.KeyCollisions

/-! Raw Appendix B block-store privacy, in the shared-output Gold,
private-channel, ideal mask-stream model. The simulators are fixed before
the history, corruption set and test. A failure handler supplies arbitrary
observations on colliding keyed tables. Its probability is charged in full. -/
namespace Shark.BlockStore
open AppendixB
open StashDPF (Scheme Tag Word)
open EpochBound (probability)

variable (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w))
variable [DecidableEq G] (pub : Public n k w p G) (db : D → Tags.Table n m G)
    (stash : K → Fin n → G) (pad : P → Fin m → G)

def dataBad (kt : DataKeyTape n m D K P) :=
  KeyCollisions.eitherTable (TagSetup.dataKeys db stash pad kt)

def dealerTables (kt : DealerKeyTape n m D K P) : TagSetup.DataTape n m G :=
  ((db kt.1.1,Tags.keyedTable stash pad kt.2),kt.1.2)

def dealerBad (kt : DealerKeyTape n m D K P) :=
  KeyCollisions.eitherTable (dealerTables db stash pad kt)

def dataRun (s : Beaver.Side) (C : Fin m → Bool) (q : Trace n m)
    (badRun : DataKeyTape n m D K P → RawEpoch.Tape T W n m k → DataEpochView T W n m k G)
    (kt : DataKeyTape n m D K P) :=
  if dataBad db stash pad kt then badRun kt
  else RawEpoch.raw ⟨pub,TagSetup.dataKeys db stash pad kt,q,C⟩ T W s

def dealerRun (C : Fin m → Bool) (q : Trace n m)
    (splits : DealerKeyTape n m D K P → DealerEpoch.Splits n m p w)
    (badRun : DealerKeyTape n m D K P → DealerCoins T W m k → DealerEpochView T W n m k G D)
    (kt : DealerKeyTape n m D K P) :=
  if dealerBad db stash pad kt then badRun kt
  else DealerEpoch.run T W pub (db kt.1.1) (Tags.keyedTable stash pad kt.2) kt.1.2 q (splits kt) kt.1.1 C

def dataLoss (s : Beaver.Side) (q : Trace n m) (C : Fin m → Bool)
    (keys : NonemptyEnumeration (DataKeyTape n m D K P)) (random : NonemptyEnumeration (TagSetup.DataTape n m G))
    (coins : NonemptyEnumeration (DataCoins T W n m k × A)) (test : A → DataEpochView T W n m k G → Bool) :=
  let H := fun cut => probability keys coins (dataHybrid T W pub db stash pad s q (disclose C q) cut) test
  let finish := fun (u : DataCoins T W n m k × A) v => test u.2
    (dataEpoch T W s pub (disclose C q) v u.1.setup u.1.slots (simulatedLookups T W (party s) u.1.dpf))
  losses H (4*m) + TagSetup.tableAdvantage keys random coins (TagSetup.dataKeys db stash pad)
    (fun u t => finish u (TagSetup.dataReal q t))

def dealerLoss (q : Trace n m) (C : Fin m → Bool)
    (keys : NonemptyEnumeration (DealerKeyTape n m D K P))
    (random : NonemptyEnumeration (TagSetup.DealerTape n m G D))
    (coins : NonemptyEnumeration (DealerCoins T W m k × A)) (test : A → DealerEpochView T W n m k G D → Bool) :=
  let H := fun cut => probability keys coins (dealerHybrid T W pub db stash pad q (disclose C q) cut) test
  let finish := fun (u : DealerCoins T W m k × A) v => test u.2
    (dealerEpoch T W pub (disclose C q) v u.1.slots (simulatedLookups T W .dealer u.1.dpf))
  losses H (4*m) + TagSetup.tableAdvantage keys random coins (TagSetup.dealerKeys stash pad)
    (fun u t => finish u (TagSetup.dealerReal db q t))

private theorem combine (a b c d r h : Rat) (hc : c ≤ h + 2*r) (hd : d ≤ r) :
    c + (a + (b+d)) ≤ (a+b) + h + 3*r := by grind only

/-- Simulator for either data server. The bound contains only explicit
single-key DPF tests, two table-PRF tests and three birthday terms. -/
theorem data_bound (s : Beaver.Side)
    (keys : NonemptyEnumeration (DataKeyTape n m D K P))
    (random : NonemptyEnumeration (TagSetup.DataTape n m G)) (alphabet : NonemptyEnumeration G) :
    ∀ (C : Fin m → Bool) (q : Trace n m) badRun
        (rawCoins : NonemptyEnumeration (RawEpoch.Tape T W n m k × A))
        (coins : NonemptyEnumeration (DataCoins T W n m k × A)) (test : A → DataEpochView T W n m k G → Bool),
      (probability keys rawCoins (dataRun T W pub db stash pad s C q badRun) test -
        probability random coins (dataSimulator T W pub s (disclose C q)) test).abs ≤
      dataLoss T W pub db stash pad s q C keys random coins test +
        TagSetup.tableAdvantage keys random KeyCollisions.unitCoins (TagSetup.dataKeys db stash pad)
          (fun _ => KeyCollisions.eitherTable) + 3 * TagSetup.birthdayRate (n+m) alphabet.tapes.length := by
  intro C q badRun rawCoins coins test
  have couple kt (ok : dataBad db stash pad kt = false) :
      UniformEquivalent (dataRun T W pub db stash pad s C q badRun kt)
        (dataHybrid T W pub db stash pad s q (disclose C q) 0 kt) := by
    rw [dataRun,ok]; simp only [Bool.false_eq_true, ↓reduceIte]
    have two := Bool.or_eq_false_iff.mp ok
    exact RawEpoch.data_to_hybrid T W pub db stash pad s q C kt
      (TagSetup.injective_of_no_collision _ two.1) (TagSetup.injective_of_no_collision _ two.2)
  have inner := data_epoch_bound T W pub db stash pad s C q keys random coins test
  have h := EpochBound.transfer keys rawCoins coins _ _ _ couple test _ _ inner
  have keyBad := KeyCollisions.keyed_tables keys random alphabet (TagSetup.dataKeys db stash pad)
  have rndBad := TagSetup.data_stash_collision random alphabet
  unfold dataLoss
  change TagSetup.badProbability keys (dataBad db stash pad) ≤ _ at keyBad
  exact Rat.le_trans h (combine _ _ _ _ _ _ keyBad rndBad)

theorem dealer_bound
    (keys : NonemptyEnumeration (DealerKeyTape n m D K P))
    (random : NonemptyEnumeration (TagSetup.DealerTape n m G D))
    (collisionTables : NonemptyEnumeration (TagSetup.DataTape n m G)) (alphabet : NonemptyEnumeration G) :
    ∀ (C : Fin m → Bool) (q : Trace n m) splits badRun
        (coins : NonemptyEnumeration (DealerCoins T W m k × A)) (test : A → DealerEpochView T W n m k G D → Bool),
      (probability keys coins (dealerRun T W pub db stash pad C q splits badRun) test -
        probability random coins (dealerSimulator T W pub db (disclose C q)) test).abs ≤
      dealerLoss T W pub db stash pad q C keys random coins test +
        TagSetup.tableAdvantage keys collisionTables KeyCollisions.unitCoins (dealerTables db stash pad)
          (fun _ => KeyCollisions.eitherTable) + 3 * TagSetup.birthdayRate (n+m) alphabet.tapes.length := by
  intro C q splits badRun coins test
  have couple kt (ok : dealerBad db stash pad kt = false) :
      UniformEquivalent (dealerRun T W pub db stash pad C q splits badRun kt)
        (dealerHybrid T W pub db stash pad q (disclose C q) 0 kt) := by
    rw [dealerRun,ok]; simp only [Bool.false_eq_true, ↓reduceIte]
    have si : Function.Injective (Tags.keyedTable stash pad kt.2) :=
      TagSetup.injective_of_no_collision _ (Bool.or_eq_false_iff.mp ok).2
    refine ⟨DealerEpoch.coupling T W pub (Tags.keyedTable stash pad kt.2) kt.1.2 q (splits kt),fun u => ?_⟩
    have h := DealerEpoch.raw_dealer_agrees T W pub (db kt.1.1) _ kt.1.2 q (splits kt) kt.1.1 C si u
    simp only [dealerHybrid,TagSetup.dealerReal,TagSetup.dealerKeys,TagSetup.selected_eq _ si]
    exact h
  have inner := dealer_epoch_bound T W pub db stash pad C q keys random coins test
  have h := EpochBound.transfer keys coins coins _ _ _ couple test _ _ inner
  have keyBad := KeyCollisions.keyed_tables keys collisionTables alphabet (dealerTables db stash pad)
  have rndBad := TagSetup.dealer_stash_collision random alphabet
  change TagSetup.badProbability keys (dealerBad db stash pad) ≤ _ at keyBad
  unfold dealerLoss
  exact Rat.le_trans h (combine _ _ _ _ _ _ keyBad rndBad)

end Shark.BlockStore
