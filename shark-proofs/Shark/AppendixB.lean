import Shark.GetCorrect
import Shark.TagSetup
import Shark.StashDPF
import Shark.ArithmeticWire
import Shark.RSSWire

/-! Joint epoch experiments in role-local coordinates. The initial game is
after the private-channel, shared-output Gold, hidden-mask and sharing
transitions. The DPF evaluator keys are still for their genuine masked points.
Tag labels have a separate type for the PRF range and are embedded into the
additive DPF domain. All later messages use the same local stash and flag. -/
namespace Shark.AppendixB

open StashDPF (Scheme Tag Word)
open ArithmeticWire (SelectorTape Noise)
open TagSetup (DataView DealerView)
open Tags (Table acceptProbability)

structure Public (n k w p : Nat) (G : Type) where
  encode : Fin n → BitVec k
  encode_injective : Function.Injective encode
  database : Fin n → Word w
  label : G → Tag p
  label_injective : Function.Injective label

def party : Beaver.Side → StashDPF.Party | .first => .one | .second => .two

structure RssTape (R : Type) where
  prev : R
  next : R
  incoming : R

def rss [Lean.Grind.CommRing R] (x : R) (t : RssTape R) :=
  RSSWire.simulate x t.prev t.next t.incoming

/-- RSSWire sends its own additive component to its successor. In the DPF's
missing-party convention these two stored components are ordered as below. -/
def pairOf (v : RSSWire.View R) := (v.sent, v.received)

abbrev Lookup (m p w : Nat) (V : Type) := Fin m → Tag p × Tag p →
  List (StashDPF.LocalRow p w) → V

variable (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w))

structure DataSetup (n m p w : Nat) where
  localKeys : Tag p × Tag p × Tag p
  blocks : Table n m (Word w)
  dbDummy : Fin m → Tag p
  stashDummy : Fin m → Tag p

structure DataSlotCoins (p k w : Nat) where
  query : BitVec k
  stashTag : Tag p
  dbTag : Tag p
  tagRSS : RssTape (Tag p)
  rowRSS : RssTape (Word w)
  tagGates : SelectorTape (Tag p) × SelectorTape (Tag p)
  wordGate : Word w × Noise (Word w)
  responseMask : Word w

structure DataSlot (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w)) (k : Nat) where
  query : BitVec k
  stashTag : Tag p
  dbTag : Tag p
  queryRSS : RSSWire.View (Tag p)
  rowRSS : RSSWire.View (Word w)
  lookup : StashDPF.WireView T W
  dbSelector : ArithmeticWire.SelectorWire (Tag p)
  stashSelector : ArithmeticWire.SelectorWire (Tag p)
  output : ArithmeticWire.GateWire (Word w) × ShareView k w

def earlier (i : Fin m) (row : Fin m → X) : List X :=
  (GetCorrect.prior i).map row

/-- The local query coordinate is this data server's incoming share. When
the client colludes, its coins equal its share to the first server. -/
def client (s : Beaver.Side) (pub : Public n k w p G) (leak : Option (Fin n))
    (own : BitVec k) := leak.map fun x =>
  (pub.encode x, (match s with | .first => own | .second => pub.encode x - own), pub.database x)

def dataEpoch (s : Beaver.Side) (pub : Public n k w p G) (leak : Leakage n m)
    (tags : DataView n m G) (setup : DataSetup n m p w) (coins : Fin m → DataSlotCoins p k w)
    (lookup : @Lookup m p w (StashDPF.WireView T W)) :=
  let row i := rss ((tags.requests i).2.1.elim 0 setup.blocks) (coins i).rowRSS
  let slot (i : Fin m) : DataSlot T W k := Id.run do
    let u := coins i
    let z := tags.requests i
    let queryRSS := rss u.stashTag u.tagRSS
    let rows := earlier i fun j => (pub.label (tags.requests j).2.2, pairOf (row j))
    let scan := lookup i (pairOf queryRSS) rows
    let ans := scan.output.getD ⟨0,0,0⟩
    return ⟨u.query, u.stashTag, u.dbTag, queryRSS, row i, scan,
      ArithmeticWire.selectorSim s ans.flagTag u.dbTag (setup.dbDummy i) (pub.label z.1) u.tagGates.1,
      ArithmeticWire.selectorSim s ans.flagTag u.stashTag (setup.stashDummy i)
        (pub.label z.2.2) u.tagGates.2,
      ArithmeticWire.wordSim s u.query ans.flagWord ans.block (row i).input u.responseMask
        (client s pub (leak i) u.query) u.wordGate⟩
  (tags,setup,slot)

structure DealerSlotCoins (p k w : Nat) where
  tagRSS : RssTape (Tag p)
  rowRSS : RssTape (Word w)
  tags : ArithmeticWire.TagTriples (Tag p)
  word : ArithmeticWire.Triple (Word w)
  query : BitVec k
  maskedReply : Word w

def dealerEpoch (pub : Public n k w p G) (leak : Leakage n m)
    (tags : DealerView n m G D) (coins : Fin m → DealerSlotCoins p k w)
    (lookup : @Lookup m p w (StashDPF.WireView T W)) :=
  let row i := rss 0 (coins i).rowRSS
  let slot (i : Fin m) := Id.run do
    let u := coins i
    let queryRSS := rss 0 u.tagRSS
    let rows := earlier i fun j => (pub.label (tags.appended j), pairOf (row j))
    let scan := lookup i (pairOf queryRSS) rows
    return (queryRSS, row i, scan, ArithmeticWire.dealerSim u.tags (pub.label (tags.appended i))
      u.word (client .first pub (leak i) u.query) u.maskedReply)
  (tags,slot)

/-- The DPF calls share no key-generation coins across slots or output rings.
Their targets can depend on the secret trace. All rows and later arithmetic
are evaluated from their actual local data by the epoch continuation. -/
def atCut (cut : Nat) (s : StashDPF.Party) (target : Fin m → Tag p)
    (coins : Fin m → StashDPF.LookupTape T W) : @Lookup m p w (StashDPF.WireView T W) :=
  fun i q rows => StashDPF.hybrid T W (cut - 4*i.val) s q rows (target i) (coins i)

def simulatedLookups (s : StashDPF.Party) (coins : Fin m → StashDPF.LookupTape T W) :
    @Lookup m p w (StashDPF.WireView T W) :=
  fun i q rows => StashDPF.simulate T W s q rows (coins i)

theorem atEnd (s : StashDPF.Party) (target : Fin m → Tag p)
    (coins : Fin m → StashDPF.LookupTape T W) :
    atCut T W (4*m) s target coins = simulatedLookups T W s coins := by
  funext i q rows
  have hi := i.isLt
  unfold atCut StashDPF.hybrid simulatedLookups StashDPF.simulate
  congr 1
  funext j
  have ord : j.ord < 4 := by cases j <;> decide
  have h : j.ord < 4 * m - 4 * i.val := by omega
  simp [StashDPF.hybridKeys, h]

private theorem triangle (x y z : Rat) : (x-z).abs ≤ (x-y).abs + (y-z).abs := by
  unfold Rat.abs
  split <;> split <;> split <;> grind

def losses (prob : Nat → Rat) : Nat → Rat
  | 0 => 0
  | k+1 => losses prob k + (prob k - prob (k+1)).abs

theorem telescope (prob : Nat → Rat) (k : Nat) : (prob 0 - prob k).abs ≤ losses prob k := by
  induction k with
  | zero => simp [losses, Rat.sub_self, Rat.abs]
  | succ k ih =>
    exact Rat.le_trans (triangle _ (prob k) _) (Rat.add_le_add_right.mpr ih)

/-- Fixing the outside coins leaves exactly one received DPF key to change
between two adjacent epoch hybrids. The challenged key's generation coins
and its companion key are absent from this continuation. -/
def challengeLookup (slot : Fin m) (lane : StashDPF.Lane) (s : StashDPF.Party)
    (target : Fin m → Tag p) (outside : (j : Fin m) → j ≠ slot → StashDPF.LookupTape T W)
    (front : StashDPF.Front T W) (helper : Word w)
    (others : (j : StashDPF.Lane) → j ≠ lane → j.Coin T W) (key : lane.Key T W) :
    @Lookup m p w (StashDPF.WireView T W) :=
  fun i q rows => if h : i = slot then
    StashDPF.continueChallenge T W lane s q rows (target slot) front helper others key
  else StashDPF.hybrid T W (4*slot.val + lane.ord - 4*i.val) s q rows (target i) (outside i h)

def challengeRun (slot : Fin m) (lane : StashDPF.Lane) (dummy : Bool) (s : StashDPF.Party)
    (target : Fin m → Tag p) (coins : Fin m → StashDPF.LookupTape T W) :=
  let t := coins slot
  challengeLookup T W slot lane s target (fun j _ => coins j) t.1.1 t.2 (fun j _ => t.1.2 j)
    (StashDPF.receiveKey T W lane (if dummy then 0 else
      StashDPF.maskedPoint T W (target slot) t.1.1 lane) (t.1.2 lane))

theorem challenge_atCut (slot : Fin m) (lane : StashDPF.Lane) (dummy : Bool) (s : StashDPF.Party)
    (target : Fin m → Tag p) (coins : Fin m → StashDPF.LookupTape T W) :
    challengeRun T W slot lane dummy s target coins =
      atCut T W (4*slot.val + lane.ord + dummy.toNat) s target coins := by
  funext i q rows
  have order : lane.ord < 4 := by cases lane <;> decide
  by_cases h : i = slot
  · subst i
    simp only [challengeRun, challengeLookup, atCut]
    cases dummy
    · simpa [Bool.toNat, StashDPF.challenge] using congrFun (StashDPF.challenge_old T W lane s q rows (target slot)) (coins slot)
    · have eq : 4 * slot.val + lane.ord + 1 - 4 * slot.val = lane.ord + 1 := by omega
      simpa [Bool.toNat, eq, StashDPF.challenge] using congrFun (StashDPF.challenge_new T W lane s q rows (target slot)) (coins slot)
  · simp only [challengeRun, challengeLookup, h, ↓reduceDIte, atCut, StashDPF.hybrid]
    congr 1
    funext j
    have diff : i.val ≠ slot.val := fun hh => h (Fin.ext hh)
    have jl : j.ord < 4 := by cases j <;> decide
    have b : dummy.toNat ≤ 1 := by cases dummy <;> decide
    have iff : (j.ord < 4 * slot.val + lane.ord - 4 * i.val) ↔
      (j.ord < 4 * slot.val + lane.ord + dummy.toNat - 4 * i.val) := by omega
    simp only [StashDPF.hybridKeys, iff]

abbrev DataKeyTape (n m : Nat) (D K P : Type) := (D × (K × P)) × Layout n m
abbrev DealerKeyTape (n m : Nat) (D K P : Type) := (D × Layout n m) × (K × P)
abbrev DataEpochView (n m k : Nat) (G : Type) :=
  DataView n m G × DataSetup n m p w × (Fin m → DataSlot T W k)
abbrev DealerEpochView (n m k : Nat) (G D : Type) :=
  DealerView n m G D × (Fin m → RSSWire.View (Tag p) × RSSWire.View (Word w) ×
    StashDPF.WireView T W × ArithmeticWire.DealerView (Tag p) k w)

structure DataCoins (n m k : Nat) where
  setup : DataSetup n m p w
  slots : Fin m → DataSlotCoins p k w
  dpf : Fin m → StashDPF.LookupTape T W

structure DealerCoins (m k : Nat) where
  slots : Fin m → DealerSlotCoins p k w
  dpf : Fin m → StashDPF.LookupTape T W

variable [DecidableEq G] (pub : Public n k w p G) (db : D → Table n m G)
    (stash : K → Fin n → G) (pad : P → Fin m → G)

def dataHybrid (s : Beaver.Side) (q : Trace n m) (leak : Leakage n m) (cut : Nat)
    (kt : DataKeyTape n m D K P) (u : DataCoins T W n m k) : DataEpochView T W n m k G :=
  let tags := TagSetup.dataReal q (TagSetup.dataKeys db stash pad kt)
  dataEpoch T W s pub leak tags u.setup u.slots
    (atCut T W cut (party s) (fun i => pub.label (stash kt.1.2.1 (q i))) u.dpf)

def dataSimulator (s : Beaver.Side) (leak : Leakage n m) (table : TagSetup.DataTape n m G)
    (u : DataCoins T W n m k) : DataEpochView T W n m k G :=
  dataEpoch T W s pub leak (TagSetup.dataSim table) u.setup u.slots
    (simulatedLookups T W (party s) u.dpf)

def dealerHybrid (q : Trace n m) (leak : Leakage n m) (cut : Nat)
    (kt : DealerKeyTape n m D K P) (u : DealerCoins T W m k) : DealerEpochView T W n m k G D :=
  let tags := TagSetup.dealerReal db q (TagSetup.dealerKeys stash pad kt)
  dealerEpoch T W pub leak tags u.slots
    (atCut T W cut .dealer (fun i => pub.label (stash kt.2.1 (q i))) u.dpf)

def dealerSimulator (leak : Leakage n m) (table : TagSetup.DealerTape n m G D)
    (u : DealerCoins T W m k) : DealerEpochView T W n m k G D :=
  dealerEpoch T W pub leak (TagSetup.dealerSim db table) u.slots
    (simulatedLookups T W .dealer u.dpf)

/-- A complete epoch in the role-local hybrid. The first term is a sum of
4m single-key DPF transitions (see challenge_atCut). The second is a tag
table oracle test, and the last is the random stash/padding collision event.
Every term is an explicitly specified experiment. -/
theorem data_epoch_bound (s : Beaver.Side) (C : Fin m → Bool) (q : Trace n m)
    (keys : NonemptyEnumeration (DataKeyTape n m D K P))
    (random : NonemptyEnumeration (TagSetup.DataTape n m G))
    (coins : NonemptyEnumeration (DataCoins T W n m k × A))
    (test : A → DataEpochView T W n m k G → Bool) :
    let leak := disclose C q
    let H := fun cut => acceptProbability keys coins id fun u kt =>
      test u.2 (dataHybrid T W pub db stash pad s q leak cut kt u.1)
    let finish := fun (u : DataCoins T W n m k × A) tags => test u.2
      (dataEpoch T W s pub leak tags u.1.setup u.1.slots (simulatedLookups T W (party s) u.1.dpf))
    (H 0 - acceptProbability random coins id (fun u t =>
      test u.2 (dataSimulator T W pub s leak t u.1))).abs ≤
      losses H (4*m) + (TagSetup.tableAdvantage keys random coins (TagSetup.dataKeys db stash pad)
        (fun u t => finish u (TagSetup.dataReal q t)) +
        TagSetup.badProbability random (fun t => TagSetup.collides t.1.2)) := by
  dsimp only
  let leak := disclose C q
  let H := fun cut => acceptProbability keys coins id fun u kt =>
    test u.2 (dataHybrid T W pub db stash pad s q leak cut kt u.1)
  let finish := fun (u : DataCoins T W n m k × A) tags => test u.2
    (dataEpoch T W s pub leak tags u.1.setup u.1.slots (simulatedLookups T W (party s) u.1.dpf))
  have last : H (4*m) = acceptProbability keys coins
      (TagSetup.dataReal q ∘ TagSetup.dataKeys db stash pad) finish := by
    simp only [H, dataHybrid, atEnd, acceptProbability, finish, Function.comp_apply, id_eq]
  apply Rat.le_trans (triangle _ (H (4*m)) _)
  have h := TagSetup.data_advantage_bound db stash pad q keys random coins finish
  rw [← last] at h
  exact Rat.le_trans (Rat.add_le_add_right.mpr (telescope H (4*m))) (Rat.add_le_add_left.mpr h)

theorem dealer_epoch_bound (C : Fin m → Bool) (q : Trace n m)
    (keys : NonemptyEnumeration (DealerKeyTape n m D K P))
    (random : NonemptyEnumeration (TagSetup.DealerTape n m G D))
    (coins : NonemptyEnumeration (DealerCoins T W m k × A))
    (test : A → DealerEpochView T W n m k G D → Bool) :
    let leak := disclose C q
    let H := fun cut => acceptProbability keys coins id fun u kt =>
      test u.2 (dealerHybrid T W pub db stash pad q leak cut kt u.1)
    let finish := fun (u : DealerCoins T W m k × A) tags => test u.2
      (dealerEpoch T W pub leak tags u.1.slots (simulatedLookups T W .dealer u.1.dpf))
    (H 0 - acceptProbability random coins id (fun u t =>
      test u.2 (dealerSimulator T W pub db leak t u.1))).abs ≤
      losses H (4*m) + (TagSetup.tableAdvantage keys random coins (TagSetup.dealerKeys stash pad)
        (fun u t => finish u (TagSetup.dealerReal db q t)) +
        TagSetup.badProbability random (fun t => TagSetup.collides t.2)) := by
  dsimp only
  let leak := disclose C q
  let H := fun cut => acceptProbability keys coins id fun u kt =>
    test u.2 (dealerHybrid T W pub db stash pad q leak cut kt u.1)
  let finish := fun (u : DealerCoins T W m k × A) tags => test u.2
    (dealerEpoch T W pub leak tags u.1.slots (simulatedLookups T W .dealer u.1.dpf))
  have last : H (4*m) = acceptProbability keys coins
      (TagSetup.dealerReal db q ∘ TagSetup.dealerKeys stash pad) finish := by
    simp only [H, dealerHybrid, atEnd, acceptProbability, finish, Function.comp_apply, id_eq]
  apply Rat.le_trans (triangle _ (H (4*m)) _)
  have h := TagSetup.dealer_advantage_bound db stash pad q keys random coins finish
  rw [← last] at h
  exact Rat.le_trans (Rat.add_le_add_right.mpr (telescope H (4*m))) (Rat.add_le_add_left.mpr h)

end Shark.AppendixB
