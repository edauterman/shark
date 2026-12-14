import Shark.PackedSeeds
import Shark.PackedSecurity

/-! Pinned packed-epoch bounds. Independent auxiliary coins and every
    additional payload are kept in the same observation throughout the
    four single-key hybrids per slot and the setup-table transitions. -/
namespace Shark.PackedSeedBound
open StashDPF (Tag Word Scheme)
open Channels (Known)
open EpochBound (probability)
open AppendixB

private def unitDecoder : Channels.Decoder m k p w Unit Unit Unit := ⟨fun _ => (),fun _ => ()⟩

theorem reassociate (keys : NonemptyEnumeration K) (paired : NonemptyEnumeration ((B × S) × A))
    (core : K → B → V) (post : S → V → X) (test : A → X → Bool) :
    probability keys paired (fun k u => post u.2 (core k u.1)) test =
      probability keys (PackedSecurity.enumerate paired PackedSecurity.assoc) core
        (fun a v => test a.2 (post a.1 v)) := by
  simp only [PackedSecurity.enumerate,PackedSecurity.assoc,probability,Tags.acceptProbability,
    List.map_map,Function.comp_def,List.length_map]

private theorem totalRisk (a b c d r z : Rat) (hc : c ≤ z+2*r) (hd : d ≤ r) :
    c+(a+(b+d)) ≤ a+b+z+3*r := by grind only

variable (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w))
variable [DecidableEq G] (pub : Public n k w p G) (db : D → Tags.Table n m G)
    (stash : K → Fin n → G) (pad : P → Fin m → G)
variable (words : Fin d → Fin n → Word w) (C : Fin m → Bool) (q : Trace n m)
    (z : PackedSeeds.Expand d m p w Seed) (seeds : Known Seed)

section Data
abbrev DataNorm (n m k d : Nat) := DataCoins T W n m k × PackedSecurity.DataExtra n m w d
variable (s : Beaver.Side) (keys : NonemptyEnumeration (DataKeyTape n m D K P))
    (random : NonemptyEnumeration (TagSetup.DataTape n m G)) (alphabet : NonemptyEnumeration G)
    (rc : NonemptyEnumeration (PackedSecurity.DataTape T W n m k d × A))
    (nc : NonemptyEnumeration (DataNorm T W n m k d × A))
    (badRun : DataKeyTape n m D K P → PackedSecurity.DataTape T W n m k d → PackedSecurity.DataView T W n m k d G)
    (test : A → PackedSecurity.DataView T W n m k d G → Bool)

def dataRaw (kt : DataKeyTape n m D K P) (t : PackedSecurity.DataTape T W n m k d) :=
  PackedSecurity.dataRun T W pub db stash pad s words C q badRun kt
    ((PackedSeeds.rawDataCoordinates T W d s).put t (PackedSeeds.dataMasks s z seeds))

def dataExtend (u : PackedSecurity.DataExtra n m w d) :=
  VectorEpoch.extend T W s pub words (disclose C q)
    (fun j => PackedSeeds.simWordCoordinates.put (u j) (PackedSeeds.dataExtraMasks s z seeds j))

def dataSim (kt : TagSetup.DataTape n m G) (t : DataNorm T W n m k d) :=
  dataExtend T W pub words C q z seeds s t.2
    (dataSimulator T W pub s (disclose C q) kt (Channels.pinData T W s z.scalar seeds t.1))

def dataRisk :=
  ConcreteSecurity.dataRisk T W pub db stash pad s C q z.scalar seeds keys random alphabet
    (PackedSecurity.enumerate nc PackedSecurity.assoc)
    (fun a v => test a.2 (dataExtend T W pub words C q z seeds s a.1 v))

theorem data_raw_bound :
    (probability keys rc (dataRaw T W pub db stash pad words C q z seeds s badRun) test -
      probability random nc (dataSim T W pub words C q z seeds s) test).abs ≤
      dataRisk T W pub db stash pad words C q z seeds s keys random alphabet nc test := by
  let ex := dataExtend T W pub words C q z seeds s
  let post := fun (a : PackedSecurity.DataExtra n m w d × A) v => test a.2 (ex a.1 v)
  let coins := PackedSecurity.enumerate nc PackedSecurity.assoc
  let control := fun kt t => dataHybrid T W pub db stash pad s q (disclose C q) 0 kt
    (Channels.pinData T W s z.scalar seeds t)
  let sim := fun kt t => dataSimulator T W pub s (disclose C q) kt (Channels.pinData T W s z.scalar seeds t)
  let norm := fun kt (u : DataNorm T W n m k d) => ex u.2 (control kt u.1)
  have couple kt (ok : BlockStore.dataBad db stash pad kt = false) :
      UniformEquivalent (dataRaw T W pub db stash pad words C q z seeds s badRun kt) (norm kt) := by
    unfold dataRaw PackedSecurity.dataRun
    rw [ok]; simp only [Bool.false_eq_true, ↓reduceIte]
    have two := Bool.or_eq_false_iff.mp ok
    exact PackedSeeds.data_normalizes T W ⟨pub,TagSetup.dataKeys db stash pad kt,q,C⟩
      (TagSetup.injective_of_no_collision _ two.1) (TagSetup.injective_of_no_collision _ two.2) s words z seeds
  have inner := Channels.data_bound T W pub db stash pad s C q z.scalar seeds
    (fun _ _ => ()) (fun _ => unitDecoder) keys random coins (fun a v => post a v.2.1)
  have ncEq := reassociate keys nc control ex test
  have simEq := reassociate random nc sim ex test
  change probability keys nc norm test = probability keys coins control post at ncEq
  change probability random nc (dataSim T W pub words C q z seeds s) test = probability random coins sim post at simEq
  have h := EpochBound.transfer keys rc nc _ norm _ couple test
    (probability random nc (dataSim T W pub words C q z seeds s) test) _
    (by rw [ncEq,simEq]; exact inner)
  have keyBad := KeyCollisions.keyed_tables keys random alphabet (TagSetup.dataKeys db stash pad)
  have rndBad := TagSetup.data_stash_collision random alphabet
  change TagSetup.badProbability keys (BlockStore.dataBad db stash pad) ≤ _ at keyBad
  exact Rat.le_trans h (totalRisk _ _ _ _ _ _ keyBad rndBad)

end Data
section Dealer
variable (keys : NonemptyEnumeration (DealerKeyTape n m D K P))
    (random : NonemptyEnumeration (TagSetup.DealerTape n m G D))
    (collisionTables : NonemptyEnumeration (TagSetup.DataTape n m G)) (alphabet : NonemptyEnumeration G)
    (rc nc : NonemptyEnumeration (PackedSecurity.DealerTape T W n m k d × A))
    (splits : DealerKeyTape n m D K P → DealerEpoch.Splits n m p w)
    (badRun : DealerKeyTape n m D K P → PackedSecurity.DealerTape T W n m k d → PackedSecurity.DealerView T W n m k d G D)
    (test : A → PackedSecurity.DealerView T W n m k d G D → Bool)

def dealerRaw (kt : DealerKeyTape n m D K P) (t : PackedSecurity.DealerTape T W n m k d) :=
  PackedSecurity.dealerRun T W pub db stash pad words C q splits badRun kt
    ((PackedSeeds.dealerCoordinates T W d).put t (PackedSeeds.dealerMasks z seeds))

def dealerExtend (u : PackedSecurity.DealerExtra n m w d) :=
  VectorDealer.extend (D := D) T W pub words (disclose C q)
    (fun j => PackedSeeds.dealerWordCoordinates.put (u j) ((PackedSeeds.dealerMasks z seeds).2 j))

def dealerSim (kt : TagSetup.DealerTape n m G D) (t : PackedSecurity.DealerTape T W n m k d) :=
  dealerExtend T W pub words C q z seeds t.2
    (dealerSimulator T W pub db (disclose C q) kt (Channels.pinDealer T W z.scalar seeds t.1))

def dealerRisk :=
  ConcreteSecurity.dealerRisk T W pub db stash pad C q z.scalar seeds keys random collisionTables alphabet
    (PackedSecurity.enumerate nc PackedSecurity.assoc)
    (fun a v => test a.2 (dealerExtend T W pub words C q z seeds a.1 v))

theorem dealer_raw_bound :
    (probability keys rc (dealerRaw T W pub db stash pad words C q z seeds splits badRun) test -
      probability random nc (dealerSim T W pub db words C q z seeds) test).abs ≤
      dealerRisk T W pub db stash pad words C q z seeds keys random collisionTables alphabet nc test := by
  let ex := dealerExtend (D := D) T W pub words C q z seeds
  let post := fun (a : PackedSecurity.DealerExtra n m w d × A) v => test a.2 (ex a.1 v)
  let coins := PackedSecurity.enumerate nc PackedSecurity.assoc
  let control := fun kt t => dealerHybrid T W pub db stash pad q (disclose C q) 0 kt
    (Channels.pinDealer T W z.scalar seeds t)
  let sim := fun kt t => dealerSimulator T W pub db (disclose C q) kt (Channels.pinDealer T W z.scalar seeds t)
  let norm := fun kt (u : PackedSecurity.DealerTape T W n m k d) => ex u.2 (control kt u.1)
  have couple kt (ok : BlockStore.dealerBad db stash pad kt = false) :
      UniformEquivalent (dealerRaw T W pub db stash pad words C q z seeds splits badRun kt) (norm kt) := by
    unfold dealerRaw PackedSecurity.dealerRun
    rw [ok]; simp only [Bool.false_eq_true, ↓reduceIte]
    have si : Function.Injective (Tags.keyedTable stash pad kt.2) :=
      TagSetup.injective_of_no_collision _ (Bool.or_eq_false_iff.mp ok).2
    simp only [norm,control,dealerHybrid,TagSetup.dealerReal,TagSetup.dealerKeys,TagSetup.selected_eq _ si]
    exact PackedSeeds.dealer_normalizes T W pub (db kt.1.1) _ kt.1.2 q (splits kt) kt.1.1 C si words z seeds
  have inner := Channels.dealer_bound T W pub db stash pad C q z.scalar seeds
    (fun _ _ => ()) (fun _ => unitDecoder) keys random coins (fun a v => post a v.2.1)
  have ncEq := reassociate keys nc control ex test
  have simEq := reassociate random nc sim ex test
  change probability keys nc norm test = probability keys coins control post at ncEq
  change probability random nc (dealerSim T W pub db words C q z seeds) test = probability random coins sim post at simEq
  have h := EpochBound.transfer keys rc nc _ norm _ couple test
    (probability random nc (dealerSim T W pub db words C q z seeds) test) _
    (by rw [ncEq,simEq]; exact inner)
  have keyBad := KeyCollisions.keyed_tables keys collisionTables alphabet (BlockStore.dealerTables db stash pad)
  have rndBad := TagSetup.dealer_stash_collision random alphabet
  change TagSetup.badProbability keys (BlockStore.dealerBad db stash pad) ≤ _ at keyBad
  exact Rat.le_trans h (totalRisk _ _ _ _ _ _ keyBad rndBad)

end Dealer
end Shark.PackedSeedBound
