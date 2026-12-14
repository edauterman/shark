import Shark.VectorDealer
import Shark.BlockStore

/-! Whole packed-block privacy in the ideal stream/shared-output Gold
hybrid. One word carries the control transcript; all additional words
share its query, DPF keys, opening tags and retained flag. -/
namespace Shark.PackedSecurity
open AppendixB
open StashDPF (Scheme Tag Word)
open EpochBound (probability)

def assoc : Iso ((A × B) × R) (A × (B × R)) :=
  ⟨fun ((a,b),r) => (a,(b,r)),fun (a,(b,r)) => ((a,b),r),fun _ => rfl,fun _ => rfl⟩

def enumerate (e : NonemptyEnumeration A) (f : Iso A B) : NonemptyEnumeration B where
  tapes := e.tapes.map f.toFun
  nodup := e.nodup.map _ (fun _ _ ne eq => ne (by simpa only [f.left_inv] using congrArg f.invFun eq))
  complete b := List.mem_map.mpr ⟨f.invFun b,e.complete _,f.right_inv _⟩
  positive := by simpa only [List.length_map] using e.positive

/-- Feed the independent payload tape to the distinguisher on the scalar
control transcript. The uniform distribution over all three tapes is identical. -/
theorem transfer (keys : NonemptyEnumeration K)
    (rawCoins : NonemptyEnumeration (X × R)) (coins : NonemptyEnumeration (B × (S × R)))
    (raw : K → X → V) (core : K → B → W) (extend : S → W → V)
    (bad : K → Bool) (h : ∀ k, bad k = false →
      UniformEquivalent (raw k) (fun u : B × S => extend u.2 (core k u.1)))
    (test : R → V → Bool) (simProb loss : Rat)
    (bound : (probability keys coins core (fun a w => test a.2 (extend a.1 w)) - simProb).abs ≤ loss) :
    (probability keys rawCoins raw test - simProb).abs ≤ TagSetup.badProbability keys bad + loss := by
  let e := enumerate coins assoc.symm
  apply EpochBound.transfer keys rawCoins e raw _ bad h test simProb loss
  simpa only [e,enumerate,assoc,Iso.symm,probability,Tags.acceptProbability,List.map_map,
    Function.comp_def,List.length_map] using bound

variable (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w))
variable [DecidableEq G] (pub : Public n k w p G) (db : D → Tags.Table n m G)
    (stash : K → Fin n → G) (pad : P → Fin m → G)

abbrev DataExtra (n m w d : Nat) := Fin d → VectorEpoch.SimTape n m w
abbrev DataTape (n m k d : Nat) := RawEpoch.Tape T W n m k × (Fin d → VectorEpoch.RawTape n m w)
abbrev DataView (n m k d : Nat) (G : Type) := DataEpochView T W n m k G ×
  (Fin d → Tags.Table n m (Word w) × (Fin m → VectorEpoch.Slot T W k))

def dataRun (s : Beaver.Side) (words : Fin d → Fin n → Word w) (C : Fin m → Bool) (q : Trace n m)
    (badRun : DataKeyTape n m D K P → DataTape T W n m k d → DataView T W n m k d G)
    (kt : DataKeyTape n m D K P) :=
  if BlockStore.dataBad db stash pad kt then badRun kt
  else VectorEpoch.raw T W ⟨pub,TagSetup.dataKeys db stash pad kt,q,C⟩ s words

/-- Each public block has one control word and d additional payload words.
The same single-key and tag oracle tests receive a joint packed observer.
There is no factor d in their number or in the birthday bound. -/
theorem data_security (s : Beaver.Side) (words : Fin d → Fin n → Word w)
    (C : Fin m → Bool) (q : Trace n m) (keys : NonemptyEnumeration (DataKeyTape n m D K P))
    (random : NonemptyEnumeration (TagSetup.DataTape n m G)) (alphabet : NonemptyEnumeration G)
    (rawCoins : NonemptyEnumeration (DataTape T W n m k d × A))
    (coins : NonemptyEnumeration (DataCoins T W n m k × (DataExtra n m w d × A)))
    (badRun : DataKeyTape n m D K P → DataTape T W n m k d → DataView T W n m k d G)
    (test : A → DataView T W n m k d G → Bool) :
    let leak := disclose C q
    let expand := VectorEpoch.extend T W s pub words leak
    let obs := fun (a : DataExtra n m w d × A) v => test a.2 (expand a.1 v)
    (probability keys rawCoins (dataRun T W pub db stash pad s words C q badRun) test -
      probability random coins (dataSimulator T W pub s leak) obs).abs ≤
      BlockStore.dataLoss T W pub db stash pad s q C keys random coins obs +
      TagSetup.tableAdvantage keys random KeyCollisions.unitCoins (TagSetup.dataKeys db stash pad)
        (fun _ => KeyCollisions.eitherTable) + 3 * TagSetup.birthdayRate (n+m) alphabet.tapes.length := by
  dsimp only
  let leak := disclose C q
  let expand := VectorEpoch.extend T W s pub words leak
  let obs := fun (a : DataExtra n m w d × A) v => test a.2 (expand a.1 v)
  let core := dataHybrid T W pub db stash pad s q leak 0
  have couple kt (ok : BlockStore.dataBad db stash pad kt = false) :
      UniformEquivalent (dataRun T W pub db stash pad s words C q badRun kt)
        (fun u : _ × DataExtra n m w d => expand u.2 (core kt u.1)) := by
    rw [dataRun,ok]; simp only [Bool.false_eq_true, ↓reduceIte]
    have two := Bool.or_eq_false_iff.mp ok
    exact VectorEpoch.data_normalizes T W ⟨pub,TagSetup.dataKeys db stash pad kt,q,C⟩
      (TagSetup.injective_of_no_collision _ two.1) (TagSetup.injective_of_no_collision _ two.2) s words
  have inner := data_epoch_bound T W pub db stash pad s C q keys random coins obs
  have h := transfer keys rawCoins coins _ core expand _ couple test _ _ inner
  have keyBad := KeyCollisions.keyed_tables keys random alphabet (TagSetup.dataKeys db stash pad)
  have rndBad := TagSetup.data_stash_collision random alphabet
  change TagSetup.badProbability keys (BlockStore.dataBad db stash pad) ≤ _ at keyBad
  have sumBound (a b c d r z : Rat) (hc : c ≤ z+2*r) (hd : d ≤ r) :
      c+(a+(b+d)) ≤ a+b+z+3*r := by grind only
  exact Rat.le_trans h (sumBound _ _ _ _ _ _ keyBad rndBad)


abbrev DealerExtra (n m w d : Nat) := Fin d → VectorDealer.Tape n m w
abbrev DealerTape (n m k d : Nat) := DealerCoins T W m k × DealerExtra n m w d
abbrev DealerView (n m k d : Nat) (G D : Type) := DealerEpochView T W n m k G D ×
  (Fin d → Tags.Table n m (Word w × Word w) × (Fin m → RSSWire.View (Word w) ×
    StashDPF.WireView T W × ArithmeticWire.Triple (Word w) × Option (ShareClientView k w)))

def dealerRun (words : Fin d → Fin n → Word w) (C : Fin m → Bool) (q : Trace n m)
    (splits : DealerKeyTape n m D K P → DealerEpoch.Splits n m p w)
    (badRun : DealerKeyTape n m D K P → DealerTape T W n m k d → DealerView T W n m k d G D)
    (kt : DealerKeyTape n m D K P) :=
  if BlockStore.dealerBad db stash pad kt then badRun kt
  else VectorDealer.raw T W pub (db kt.1.1) (Tags.keyedTable stash pad kt.2)
    kt.1.2 q (splits kt) kt.1.1 C words

theorem dealer_security (words : Fin d → Fin n → Word w)
    (C : Fin m → Bool) (q : Trace n m) (keys : NonemptyEnumeration (DealerKeyTape n m D K P))
    (random : NonemptyEnumeration (TagSetup.DealerTape n m G D))
    (collisionTables : NonemptyEnumeration (TagSetup.DataTape n m G)) (alphabet : NonemptyEnumeration G)
    (rawCoins : NonemptyEnumeration (DealerTape T W n m k d × A))
    (coins : NonemptyEnumeration (DealerCoins T W m k × (DealerExtra n m w d × A)))
    (splits : DealerKeyTape n m D K P → DealerEpoch.Splits n m p w)
    (badRun : DealerKeyTape n m D K P → DealerTape T W n m k d → DealerView T W n m k d G D)
    (test : A → DealerView T W n m k d G D → Bool) :
    let leak := disclose C q
    let expand := VectorDealer.extend (D := D) T W pub words leak
    let obs := fun (a : DealerExtra n m w d × A) v => test a.2 (expand a.1 v)
    (probability keys rawCoins (dealerRun T W pub db stash pad words C q splits badRun) test -
      probability random coins (dealerSimulator T W pub db leak) obs).abs ≤
      BlockStore.dealerLoss T W pub db stash pad q C keys random coins obs +
      TagSetup.tableAdvantage keys collisionTables KeyCollisions.unitCoins (BlockStore.dealerTables db stash pad)
        (fun _ => KeyCollisions.eitherTable) + 3 * TagSetup.birthdayRate (n+m) alphabet.tapes.length := by
  dsimp only
  let leak := disclose C q
  let expand := VectorDealer.extend (D := D) T W pub words leak
  let obs := fun (a : DealerExtra n m w d × A) v => test a.2 (expand a.1 v)
  let core := dealerHybrid T W pub db stash pad q leak 0
  have couple kt (ok : BlockStore.dealerBad db stash pad kt = false) :
      UniformEquivalent (dealerRun T W pub db stash pad words C q splits badRun kt)
        (fun u : _ × DealerExtra n m w d => expand u.2 (core kt u.1)) := by
    rw [dealerRun,ok]; simp only [Bool.false_eq_true, ↓reduceIte]
    have si : Function.Injective (Tags.keyedTable stash pad kt.2) :=
      TagSetup.injective_of_no_collision _ (Bool.or_eq_false_iff.mp ok).2
    simp only [core,dealerHybrid,TagSetup.dealerReal,TagSetup.dealerKeys,TagSetup.selected_eq _ si]
    exact VectorDealer.dealer_normalizes T W pub (db kt.1.1) _ kt.1.2 q (splits kt) kt.1.1 C si words
  have inner := dealer_epoch_bound T W pub db stash pad C q keys random coins obs
  have h := transfer keys rawCoins coins _ core expand _ couple test _ _ inner
  have keyBad := KeyCollisions.keyed_tables keys collisionTables alphabet (BlockStore.dealerTables db stash pad)
  have rndBad := TagSetup.dealer_stash_collision random alphabet
  change TagSetup.badProbability keys (BlockStore.dealerBad db stash pad) ≤ _ at keyBad
  have sumBound (a b c d r z : Rat) (hc : c ≤ z+2*r) (hd : d ≤ r) :
      c+(a+(b+d)) ≤ a+b+z+3*r := by grind only
  exact Rat.le_trans h (sumBound _ _ _ _ _ _ keyBad rndBad)

end Shark.PackedSecurity
