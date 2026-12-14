import Shark.PackedFrames
import Shark.PackedSeedBound

/-! Real-kernel simulation of all words of a packed block, including the
    joint ciphertext of each packed reply. The hidden edge generates the
    masks for every word of every slot from one seed. -/
namespace Shark.PackedConcrete
open AppendixB Channels
open PrimitiveBoundary (Contracts Admissible Consistent Real Simulator History schedule tapeLaw)
open ConcreteSecurity (Failure bit realGame simulated observer prgLoss)
open StashDPF (Scheme Tag Word)

variable (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w))
variable [DecidableEq G] (pub : Public n k w p G)
    (db : D → Tags.Table n m G) (stash : K → Fin n → G) (pad : P → Fin m → G)
    (pack : PackedFrames.Pack w d bw) (words : Fin d → Fin n → Word w)
    (C : Fin m → Bool) (q : Trace n m) (expand : PackedSeeds.Expand d m p w Seed)
    (known : Known Seed) (headers : Fin m → Packet → H)

section Data
variable (s : Beaver.Side)
    (keys : NonemptyEnumeration (DataKeyTape n m D K P))
    (random : NonemptyEnumeration (TagSetup.DataTape n m G)) (alphabet : NonemptyEnumeration G)
    (rc : NonemptyEnumeration (PackedSecurity.DataTape T W n m k d × A))
    (nc : NonemptyEnumeration ((DataCoins T W n m k × PackedSecurity.DataExtra n m w d) × A))
    (keyValues : DataKeyTape n m D K P → Frames.KeyValues p)
    (fail : DataKeyTape n m D K P → PackedSecurity.DataTape T W n m k d →
      Failure m k p bw (PackedSecurity.DataView T W n m k d G))

def dataFrames (kt : DataKeyTape n m D K P) (t : PackedSecurity.DataTape T W n m k d) :=
  let u := (PackedSeeds.rawDataCoordinates T W d s).put t (PackedSeeds.dataMasks s expand known)
  if BlockStore.dataBad db stash pad kt then (fail kt u).frames else
    PackedFrames.rawData T W pack ⟨pub,TagSetup.dataKeys db stash pad kt,q,C⟩ s words (keyValues kt) u

/-- All words in one client reply are encrypted in one primitive call. This
    fixed simulator takes the permitted disclosure and the independently
    sampled tables and packed coins. -/
def dataSimulator (leak : Leakage n m) (kt : TagSetup.DataTape n m G)
    (t : PackedSeedBound.DataNorm T W n m k d) :=
  VectorEpoch.extend T W s pub words leak
    (fun j => PackedSeeds.simWordCoordinates.put (t.2 j) (PackedSeeds.dataExtraMasks s expand known j))
    (AppendixB.dataSimulator T W pub s leak kt (pinData T W s expand.scalar known t.1))

theorem data_security (hidden : NonemptyEnumeration Seed) (streams : NonemptyEnumeration (PackedSeeds.DataStream d m p w))
    (R : Real m k p bw H GW TW) (S : Simulator m k p bw H GW TW Coin)
    (test : A → Known Seed → PackedSecurity.DataView T W n m k d G → History m GW TW → Bool)
    (eg ec : Rat) (valid : GoldCall m → PrimitiveBoundary.GoldFrame m k p → Prop)
    (gtests : (GW → Rat) → Prop) (ctests : (TW → Rat) → Prop)
    (bounds : Contracts (Frames.asRole s) R S valid gtests ctests eg ec)
    (badCons : ∀ kt t, BlockStore.dataBad db stash pad kt = true →
      Consistent (Frames.asRole s) (fail kt t).frames (PackedFrames.dataPorts T W pack headers (fail kt t).view)) :
    let core := PackedSeedBound.dataRaw T W pub db stash pad words C q expand known s (fun kt t => (fail kt t).view)
    let frames := dataFrames T W pub db stash pad pack words C q expand known s keyValues fail
    let ports := PackedFrames.dataPorts (n := n) (G := G) T W pack headers
    let obs := fun a => test a known
    let sim := dataSimulator T W pub words expand known s (disclose C q)
    let L := PackedSeeds.oppositeData (n := n) (k := k) T W d s
    (∀ kt t j, valid j ((frames kt t).gold j)) →
    (∀ kt t a, Admissible S (ports (core kt t)) (fun h => bit (obs a (core kt t) h))
        gtests ctests (schedule m) []) →
    (realGame keys rc L hidden (PackedSeeds.dataExpansion s expand) core frames ports R obs -
      simulated random nc sim ports S obs).abs ≤
      (3*(m : Rat))*eg + (4*(m : Rat))*ec +
      prgLoss keys rc L hidden (PackedSeeds.dataExpansion s expand) streams core ports S obs +
      (tapeLaw S.coins (schedule m).length).mean fun cs =>
        PackedSeedBound.dataRisk T W pub db stash pad words C q expand known s keys random alphabet nc
          (observer S ports obs cs) := by
  dsimp only
  intro frameOK allowed
  apply ConcreteSecurity.compose
  · intro kt t a
    apply PrimitiveBoundary.contracts_local (Frames.asRole s) _ _ _ _ _ _ _ _ (frameOK kt t) bounds (allowed kt t a)
    simp only [PackedSeedBound.dataRaw, dataFrames, PackedSecurity.dataRun]
    split
    next h => exact badCons kt _ h
    next => exact PackedFrames.data_consistent T W pack _ s words _ _ headers
  · intro cs
    exact PackedSeedBound.data_raw_bound T W pub db stash pad words C q expand known s keys random alphabet rc nc
      (fun kt t => (fail kt t).view) _

end Data

abbrev DealerTape (n m k d : Nat) := DealerCoins T W m k × (Fin d → VectorDealer.Tape n m w)
section Dealer
variable (keys : NonemptyEnumeration (DealerKeyTape n m D K P))
    (random : NonemptyEnumeration (TagSetup.DealerTape n m G D))
    (collisionTables : NonemptyEnumeration (TagSetup.DataTape n m G)) (alphabet : NonemptyEnumeration G)
    (coins : NonemptyEnumeration (DealerTape T W n m k d × A))
    (splits : DealerKeyTape n m D K P → DealerEpoch.Splits n m p w)
    (shares : DealerKeyTape n m D K P → Frames.KeyValues p × Frames.KeyValues p)
    (fail : DealerKeyTape n m D K P → DealerTape T W n m k d →
      Failure m k p bw (PackedFrames.DealerView T W n m k d G D))

def dealerFrames (kt : DealerKeyTape n m D K P) (t : DealerTape T W n m k d) :=
  let u := (PackedSeeds.dealerCoordinates T W d).put t (PackedSeeds.dealerMasks expand known)
  if BlockStore.dealerBad db stash pad kt then (fail kt u).frames else
    PackedFrames.rawDealer T W pack pub (db kt.1.1) (Tags.keyedTable stash pad kt.2) kt.1.2 q
      (splits kt) words (shares kt) u

/-- The dealer keeps the actual database key, layout and two incident
    seeds. Its independent simulator tape supplies every packed payload. -/
def dealerSimulator (leak : Leakage n m) (kt : TagSetup.DealerTape n m G D) (t : DealerTape T W n m k d) :=
  let u := (PackedSeeds.dealerCoordinates T W d).put t (PackedSeeds.dealerMasks expand known)
  VectorDealer.extend T W pub words leak u.2 (AppendixB.dealerSimulator T W pub db leak kt u.1)

theorem dealer_security (hidden : NonemptyEnumeration Seed) (streams : NonemptyEnumeration (PackedSeeds.DealerStream d m p w))
    (R : Real m k p bw H GW TW) (S : Simulator m k p bw H GW TW Coin)
    (test : A → Known Seed → PackedFrames.DealerView T W n m k d G D → History m GW TW → Bool)
    (eg ec : Rat) (valid : GoldCall m → PrimitiveBoundary.GoldFrame m k p → Prop)
    (gtests : (GW → Rat) → Prop) (ctests : (TW → Rat) → Prop)
    (bounds : Contracts .shuffler R S valid gtests ctests eg ec)
    (badCons : ∀ kt t, BlockStore.dealerBad db stash pad kt = true →
      Consistent .shuffler (fail kt t).frames (PackedFrames.dealerPorts T W pack headers (fail kt t).view)) :
    let core := PackedSeedBound.dealerRaw T W pub db stash pad words C q expand known splits (fun kt t => (fail kt t).view)
    let frames := dealerFrames T W pub db stash pad pack words q expand known splits shares fail
    let ports := PackedFrames.dealerPorts (n := n) (G := G) (D := D) T W pack headers
    let obs := fun a => test a known
    let sim := dealerSimulator T W pub db words expand known (disclose C q)
    let L := PackedSeeds.oppositeDealer (n := n) (k := k) T W d
    (∀ kt t j, valid j ((frames kt t).gold j)) →
    (∀ kt t a, Admissible S (ports (core kt t)) (fun h => bit (obs a (core kt t) h))
        gtests ctests (schedule m) []) →
    (realGame keys coins L hidden (PackedSeeds.dealerExpansion expand) core frames ports R obs -
      simulated random coins sim ports S obs).abs ≤
      (3*(m : Rat))*eg + (4*(m : Rat))*ec +
      prgLoss keys coins L hidden (PackedSeeds.dealerExpansion expand) streams core ports S obs +
      (tapeLaw S.coins (schedule m).length).mean fun cs =>
        PackedSeedBound.dealerRisk T W pub db stash pad words C q expand known keys random collisionTables alphabet coins
          (observer S ports obs cs) := by
  dsimp only
  intro frameOK allowed
  apply ConcreteSecurity.compose
  · intro kt t a
    apply PrimitiveBoundary.contracts_local .shuffler _ _ _ _ _ _ _ _ (frameOK kt t) bounds (allowed kt t a)
    simp only [PackedSeedBound.dealerRaw, dealerFrames, PackedSecurity.dealerRun]
    split
    next h => exact badCons kt _ h
    next => exact PackedFrames.dealer_consistent T W pack pub _ _ _ q (splits kt) words _ _ C _ headers
  · intro cs
    exact PackedSeedBound.dealer_raw_bound T W pub db stash pad words C q expand known keys random
      collisionTables alphabet coins coins splits (fun kt t => (fail kt t).view) _

end Dealer

end Shark.PackedConcrete
