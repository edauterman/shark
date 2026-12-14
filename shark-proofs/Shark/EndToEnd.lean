import Shark.PackedConcrete
import Shark.SecurityTheorem

/-! A simulation statement for the packed, role-projected primitive-kernel
    experiment. The simulator is fixed before the corruption schedule, request
    sequence and observer. It emits the revealed seeds, packed role/client core
    and chronological Gold/transport wires. Computational assumptions concern
    the concrete one-stream, single-key, tag-table and per-call challenges. -/
namespace Shark.EndToEnd
open StashDPF (Scheme Tag Word)
open SecurityTheorem (Role)
open PrimitiveBoundary (History Real Simulator Contracts Consistent Admissible tapeLaw schedule)
open ConcreteSecurity (bit)
open EpochBound (NegligibleRate)

structure Parameters extends SecurityTheorem.Parameters where
  d : Nat -- additional payload words after the first
  Seed : Type
  Header : Type
  GoldWire : Type
  PacketWire : Type
  Coin : Type
  words : Fin d → Fin n → Word w
  expand : PackedSeeds.Expand d m p w Seed
  known : Channels.Known Seed
  headers : Fin m → Channels.Packet → Header
  seedShape : Circuits.Shape Seed
  headerShape : Circuits.Shape Header
  goldWireShape : Circuits.Shape GoldWire
  packetWireShape : Circuits.Shape PacketWire
  coinShape : Circuits.Shape Coin

instance (x : Parameters) : Circuits.Shape x.Seed := x.seedShape
instance (x : Parameters) : Circuits.Shape x.Header := x.headerShape
instance (x : Parameters) : Circuits.Shape x.GoldWire := x.goldWireShape
instance (x : Parameters) : Circuits.Shape x.PacketWire := x.packetWireShape
instance (x : Parameters) : Circuits.Shape x.Coin := x.coinShape

variable (x : Parameters) (r : Role)
abbrev Width := PackedFrames.packedWidth x.w x.d
def pack : PackedFrames.Pack x.w x.d (Width x) := fun first tail => PackedFrames.packWords first tail
abbrev Key := SecurityTheorem.KeySpace x.toParameters r
abbrev Table := SecurityTheorem.Tables x.toParameters r
abbrev Wire := History x.m x.GoldWire x.PacketWire
abbrev Raw : Type := match r with
  | .data _ => PackedSecurity.DataTape x.tagDPF x.wordDPF x.n x.m x.k x.d
  | .dealer => PackedConcrete.DealerTape x.tagDPF x.wordDPF x.n x.m x.k x.d
abbrev Norm : Type := match r with
  | .data _ => PackedSeedBound.DataNorm x.tagDPF x.wordDPF x.n x.m x.k x.d
  | .dealer => PackedConcrete.DealerTape x.tagDPF x.wordDPF x.n x.m x.k x.d
abbrev View : Type := match r with
  | .data _ => PackedSecurity.DataView x.tagDPF x.wordDPF x.n x.m x.k x.d x.G
  | .dealer => PackedFrames.DealerView x.tagDPF x.wordDPF x.n x.m x.k x.d x.G x.D
abbrev StreamSpace : Type := match r with
  | .data _ => PackedSeeds.DataStream x.d x.m x.p x.w
  | .dealer => PackedSeeds.DealerStream x.d x.m x.p x.w
abbrev KeyShares : Type := match r with
  | .data _ => Frames.KeyValues x.p
  | .dealer => Frames.KeyValues x.p × Frames.KeyValues x.p

def shareRole : ShareRole := match r with | .data s => Frames.asRole s | .dealer => .shuffler

abbrev Transcript := Channels.Known x.Seed × View x r × Wire x
abbrev TapeSimulator := Leakage x.n x.m → Table x r → Norm x r → List x.Coin → Transcript x r

abbrev RealKernel := Real x.m x.k x.p (Width x) x.Header x.GoldWire x.PacketWire
abbrev SimKernel := Simulator x.m x.k x.p (Width x) x.Header x.GoldWire x.PacketWire x.Coin

abbrev SplitInput : Type := match r with
  | .data _ => Unit
  | .dealer => Key x .dealer → DealerEpoch.Splits x.n x.m x.p x.w

structure Instantiation where
  real : RealKernel x
  sim : SimKernel x
  keys : NonemptyEnumeration (Key x r)
  random : NonemptyEnumeration (Table x r)
  collisionTables : NonemptyEnumeration (TagSetup.DataTape x.n x.m x.G)
  hidden : NonemptyEnumeration x.Seed
  streams : NonemptyEnumeration (StreamSpace x r)
  keyShares : Key x r → KeyShares x r
  splits : SplitInput x r
  goldError : Rat
  channelError : Rat
  valid : Channels.GoldCall x.m → PrimitiveBoundary.GoldFrame x.m x.k x.p → Prop
  goldTests : (x.GoldWire → Rat) → Prop
  channelTests : (x.PacketWire → Rat) → Prop
  contracts : Contracts (shareRole r) real sim valid goldTests channelTests goldError channelError

/-- Dealer normalization is a permutation of the same tape type. -/
abbrev SeparateRawCoins (A : Type) : Type := match r with
  | .data s => NonemptyEnumeration (Raw x (.data s) × A)
  | .dealer => Unit

structure Trial where
  query : Trace x.n x.m
  corrupt : Fin x.m → Bool
  Aux : Type
  rawCoins : SeparateRawCoins x r Aux
  coins : NonemptyEnumeration (Norm x r × Aux)
  failure : Key x r → Raw x r → ConcreteSecurity.Failure x.m x.k x.p (Width x) (View x r)
  test : Aux → Channels.Known x.Seed → View x r → Wire x → Bool

def ports : View x r → PrimitiveBoundary.Ports x.m x.k x.p (Width x) x.Header := match r with
  | .data _ => PackedFrames.dataPorts x.tagDPF x.wordDPF (pack x) x.headers
  | .dealer => PackedFrames.dealerPorts x.tagDPF x.wordDPF (pack x) x.headers

def simCore : Leakage x.n x.m → Table x r → Norm x r → View x r := match r with
  | .data s => PackedConcrete.dataSimulator x.tagDPF x.wordDPF x.store x.words x.expand x.known s
  | .dealer => PackedConcrete.dealerSimulator x.tagDPF x.wordDPF x.store x.db x.words x.expand x.known

/-- Independent normalized random-table/epoch tapes and one wire coin for
    each scheduled site are the explicit random inputs of this sampler. -/
def simulate (S : SimKernel x) : TapeSimulator x r := fun leak key tape coins =>
  let v := simCore x r leak key tape
  (x.known,v,PrimitiveBoundary.decode S (ports x r v) coins)

def idealProbability (e : Instantiation x r) (t : Trial x r) (sampler : TapeSimulator x r) :=
  ConcreteSecurity.expectation e.random t.coins fun key a u =>
    (tapeLaw e.sim.coins (schedule x.m).length).mean fun cs =>
      let out := sampler (disclose t.corrupt t.query) key a cs
      bit (t.test u out.1 out.2.1 out.2.2)

def rawCore : Instantiation x r → Trial x r → Key x r → Raw x r → View x r := match r with
  | .data s => fun _ t => PackedSeedBound.dataRaw x.tagDPF x.wordDPF x.store x.db x.stash x.pad x.words
      t.corrupt t.query x.expand x.known s (fun k a => (t.failure k a).view)
  | .dealer => fun e t => PackedSeedBound.dealerRaw x.tagDPF x.wordDPF x.store x.db x.stash x.pad x.words
      t.corrupt t.query x.expand x.known e.splits (fun k a => (t.failure k a).view)

def frames : Instantiation x r → Trial x r → Key x r → Raw x r →
    PrimitiveBoundary.Frames x.m x.k x.p (Width x) := match r with
  | .data s => fun e t => PackedConcrete.dataFrames x.tagDPF x.wordDPF x.store x.db x.stash x.pad
      (pack x) x.words t.corrupt t.query x.expand x.known s e.keyShares t.failure
  | .dealer => fun e t => PackedConcrete.dealerFrames x.tagDPF x.wordDPF x.store x.db x.stash x.pad
      (pack x) x.words t.query x.expand x.known e.splits e.keyShares t.failure

def opposite : ChannelsRaw.Coordinates (Raw x r) (StreamSpace x r) := match r with
  | .data s => PackedSeeds.oppositeData x.tagDPF x.wordDPF x.d s
  | .dealer => PackedSeeds.oppositeDealer x.tagDPF x.wordDPF x.d

def expanded : x.Seed → StreamSpace x r := match r with
  | .data s => PackedSeeds.dataExpansion s x.expand
  | .dealer => PackedSeeds.dealerExpansion x.expand

def keyBad : Key x r → Bool := match r with
  | .data _ => BlockStore.dataBad x.db x.stash x.pad
  | .dealer => BlockStore.dealerBad x.db x.stash x.pad

def realCoins : (t : Trial x r) → NonemptyEnumeration (Raw x r × t.Aux) := match r with
  | .data _ => fun t => t.rawCoins
  | .dealer => fun t => t.coins

def realProbability (e : Instantiation x r) (t : Trial x r) :=
  ConcreteSecurity.realGame e.keys (realCoins x r t) (opposite x r) e.hidden (expanded x r)
    (rawCore x r e t) (frames x r e t) (ports x r) e.real (fun a => t.test a x.known)

def streamAdvantage (e : Instantiation x r) (t : Trial x r) :=
  ConcreteSecurity.prgLoss e.keys (realCoins x r t) (opposite x r) e.hidden (expanded x r) e.streams
    (rawCore x r e t) (ports x r) e.sim (fun a => t.test a x.known)

/-- The four single-key replacements per slot, the observed label and collision
    table games, and the finite-range birthday term under the joint packed test. -/
def coreRisk : Instantiation x r → Trial x r → List x.Coin → Rat := match r with
  | .data s => fun e t cs => PackedSeedBound.dataRisk x.tagDPF x.wordDPF x.store x.db x.stash x.pad x.words
      t.corrupt t.query x.expand x.known s e.keys e.random x.alphabet t.coins
      (ConcreteSecurity.observer e.sim (ports x (.data s)) (fun a => t.test a x.known) cs)
  | .dealer => fun e t cs => PackedSeedBound.dealerRisk x.tagDPF x.wordDPF x.store x.db x.stash x.pad x.words
      t.corrupt t.query x.expand x.known e.keys e.random e.collisionTables x.alphabet t.coins
      (ConcreteSecurity.observer e.sim (ports x .dealer) (fun a => t.test a x.known) cs)

/-- Domain/encoding validity, endpoint agreement on arbitrary collision
    handling and admissibility of the resulting efficient primitive callbacks. -/
structure WellFormed (e : Instantiation x r) (t : Trial x r) : Prop where
  bad : ∀ k a, keyBad x r k = true → Consistent (shareRole r)
    (t.failure k a).frames (ports x r (t.failure k a).view)
  inputs : ∀ k a j, e.valid j ((frames x r e t k a).gold j)
  callbacks : ∀ k a u, Admissible e.sim (ports x r (rawCore x r e t k a))
    (fun h => bit (t.test u x.known (rawCore x r e t k a) h)) e.goldTests e.channelTests (schedule x.m) []

private theorem ideal_eq (e : Instantiation x r) (t : Trial x r) :
    idealProbability x r e t (simulate x r e.sim) =
      ConcreteSecurity.simulated e.random t.coins (simCore x r (disclose t.corrupt t.query))
        (ports x r) e.sim (fun u => t.test u x.known) := by
  simp only [idealProbability, simulate, ConcreteSecurity.simulated, PrimitiveBoundary.idealRun_decode]

theorem finite_bound (e : Instantiation x r) (t : Trial x r) (h : WellFormed x r e t) :
    (realProbability x r e t - idealProbability x r e t (simulate x r e.sim)).abs ≤
      (3*(x.m : Rat))*e.goldError + (4*(x.m : Rat))*e.channelError + streamAdvantage x r e t +
      (tapeLaw e.sim.coins (schedule x.m).length).mean (coreRisk x r e t) := by
  rw [ideal_eq]
  cases r with
  | data s =>
    exact PackedConcrete.data_security x.tagDPF x.wordDPF x.store x.db x.stash x.pad
      (pack x) x.words t.corrupt t.query x.expand x.known x.headers s e.keys e.random
      x.alphabet t.rawCoins t.coins e.keyShares t.failure e.hidden e.streams e.real e.sim t.test
      e.goldError e.channelError e.valid e.goldTests e.channelTests e.contracts h.bad h.inputs h.callbacks
  | dealer =>
    exact PackedConcrete.dealer_security x.tagDPF x.wordDPF x.store x.db x.stash x.pad
      (pack x) x.words t.corrupt t.query x.expand x.known x.headers e.keys e.random
      e.collisionTables x.alphabet t.coins e.splits e.keyShares t.failure e.hidden e.streams e.real e.sim t.test
      e.goldError e.channelError e.valid e.goldTests e.channelTests e.contracts h.bad h.inputs h.callbacks

structure Challenges where
  dpf : Nat → Rat
  label : Rat

/-- Hybrid-cut and PRF-table tests with the fixed wire-simulator coins in the
    distinguisher. All packed payloads remain part of the challenged joint view. -/
def challenges : Instantiation x r → Trial x r → List x.Coin → Challenges := match r with
  | .data s => fun e t cs =>
    let leak := disclose t.corrupt t.query
    let prep := Channels.pinData (n := x.n) (k := x.k) x.tagDPF x.wordDPF s x.expand.scalar x.known
    let obs := ConcreteSecurity.observer e.sim (ports x (.data s)) (fun a => t.test a x.known) cs
    let coins := PackedSecurity.enumerate t.coins PackedSecurity.assoc
    let see := fun (u : PackedSecurity.DataExtra x.n x.m x.w x.d × t.Aux) v => obs u.2
      (PackedSeedBound.dataExtend x.tagDPF x.wordDPF x.store x.words t.corrupt t.query x.expand x.known s u.1 v)
    ⟨fun cut => EpochBound.probability e.keys coins (fun k u =>
      AppendixB.dataHybrid x.tagDPF x.wordDPF x.store x.db x.stash x.pad s t.query leak cut k (prep u)) see,
     TagSetup.tableAdvantage e.keys e.random coins (TagSetup.dataKeys x.db x.stash x.pad) fun u tab =>
       let a := prep u.1
       see u.2 (AppendixB.dataEpoch x.tagDPF x.wordDPF s x.store leak (TagSetup.dataReal t.query tab)
         a.setup a.slots (AppendixB.simulatedLookups x.tagDPF x.wordDPF (AppendixB.party s) a.dpf))⟩
  | .dealer => fun e t cs =>
    let leak := disclose t.corrupt t.query
    let prep := Channels.pinDealer (k := x.k) x.tagDPF x.wordDPF x.expand.scalar x.known
    let obs := ConcreteSecurity.observer e.sim (ports x .dealer) (fun a => t.test a x.known) cs
    let coins := PackedSecurity.enumerate t.coins PackedSecurity.assoc
    let see := fun (u : PackedSecurity.DealerExtra x.n x.m x.w x.d × t.Aux) v => obs u.2
      (PackedSeedBound.dealerExtend x.tagDPF x.wordDPF x.store x.words t.corrupt t.query x.expand x.known u.1 v)
    ⟨fun cut => EpochBound.probability e.keys coins (fun k u =>
      AppendixB.dealerHybrid x.tagDPF x.wordDPF x.store x.db x.stash x.pad t.query leak cut k (prep u)) see,
     TagSetup.tableAdvantage e.keys e.random coins (TagSetup.dealerKeys x.stash x.pad) fun u tab =>
       let a := prep u.1
       see u.2 (AppendixB.dealerEpoch x.tagDPF x.wordDPF x.store leak (TagSetup.dealerReal x.db t.query tab)
         a.slots (AppendixB.simulatedLookups x.tagDPF x.wordDPF .dealer a.dpf))⟩

def collisionTest (e : Instantiation x r) :=
  SecurityTheorem.collisionTest x.toParameters r ⟨e.keys,e.random,e.collisionTables⟩

theorem coreRisk_eq (e : Instantiation x r) (t : Trial x r) (cs : List x.Coin) :
    let games := challenges x r e t cs
    coreRisk x r e t cs = AppendixB.losses games.dpf (4*x.m) + games.label +
      collisionTest x r e + SecurityTheorem.birthday x.toParameters := by cases r <;> rfl

private theorem single_key_sum (f : Nat → Rat) (n : Nat) (rate : Rat)
    (bound : ∀ j < n, (f j-f (j+1)).abs ≤ rate) : AppendixB.losses f n ≤ (n : Rat)*rate := by
  induction n with
  | zero => simp [AppendixB.losses]
  | succ n ih =>
    have a := ih (fun i hi => bound i (by omega))
    have b := bound n (by omega)
    simp only [AppendixB.losses,Rat.natCast_add,show ((1 : Nat) : Rat) = 1 from rfl,
      Rat.add_mul,Rat.one_mul]
    exact Rat.le_trans (Rat.add_le_add_right.mpr a) (Rat.add_le_add_left.mpr b)

/-- The public role chooses one explicit leakage-only simulator for the entire
    family before any trace or test is supplied. All dimensions and primitive
    types can vary with the security parameter. The computational bounds below
    apply to explicit primitive challenges; "efficient" selects the adversary
    family and the per-call contracts in the instantiation select admissible
    Gold/transport distinguishers. -/
theorem packed_epoch_security (cfg : Nat → Parameters) (role : Role)
    (inst : ∀ l, Instantiation (cfg l) role)
    (efficient : (∀ l, Trial (cfg l) role) → Prop)
    (slots : ∃ a z : Nat, ∀ l, (cfg l).m ≤ a*(l+1)^z)
    (goldPos : ∀ l, 0 ≤ (inst l).goldError)
    (goldSmall : NegligibleRate (fun l => (inst l).goldError))
    (channelPos : ∀ l, 0 ≤ (inst l).channelError)
    (channelSmall : NegligibleRate (fun l => (inst l).channelError))
    (stream : ∀ t, efficient t → NegligibleRate (fun l => streamAdvantage (cfg l) role (inst l) (t l)))
    (dpf : ∀ t, efficient t → ∃ rate : Nat → Rat, (∀ l, 0 ≤ rate l) ∧ NegligibleRate rate ∧
      ∀ l cs j, j < 4*(cfg l).m →
        let P := (challenges (cfg l) role (inst l) (t l) cs).dpf
        (P j-P (j+1)).abs ≤ rate l)
    (labels : ∀ t, efficient t → ∃ rate : Nat → Rat, NegligibleRate rate ∧
      ∀ l cs, (challenges (cfg l) role (inst l) (t l) cs).label ≤ rate l)
    (collision : NegligibleRate (fun l => collisionTest (cfg l) role (inst l)))
    (range : NegligibleRate (fun l => SecurityTheorem.birthday (cfg l).toParameters)) :
    ∃ sampler : ∀ l, TapeSimulator (cfg l) role,
      ∀ t, efficient t → (∀ l, WellFormed (cfg l) role (inst l) (t l)) →
        NegligibleRate (fun l =>
          (realProbability (cfg l) role (inst l) (t l) -
            idealProbability (cfg l) role (inst l) (t l) (sampler l)).abs) := by
  refine ⟨fun l => simulate (cfg l) role (inst l).sim,fun t ht wf => ?_⟩
  obtain ⟨kd,kpos,knegl,kbound⟩ := dpf t ht
  obtain ⟨tag,tnegl,tbound⟩ := labels t ht
  let multi := fun l => (4*((cfg l).m : Rat))*kd l
  let col := fun l => collisionTest (cfg l) role (inst l)
  let bday := fun l => SecurityTheorem.birthday (cfg l).toParameters
  let total := fun l => multi l + tag l + col l + bday l
  have mnegl : NegligibleRate multi := ConcreteSecurity.polynomial_product _ kd 4 slots kpos knegl
  have small : NegligibleRate total :=
    EpochBound.negligible_transfer _ _ _ (fun _ => Rat.le_refl)
      (EpochBound.negligible_transfer _ _ _ (fun _ => Rat.le_refl)
        (EpochBound.negligible_transfer _ _ _ (fun _ => Rat.le_refl) mnegl tnegl) collision) range
  apply ConcreteSecurity.negligible_lift (fun l => (cfg l).m) (fun l => List (cfg l).Coin)
    (fun l => tapeLaw (inst l).sim.coins (schedule (cfg l).m).length)
    (fun l => coreRisk (cfg l) role (inst l) (t l)) _ _ _ _ total
    (fun l => finite_bound _ _ _ _ (wf l)) slots goldPos goldSmall channelPos channelSmall (stream t ht) _ small
  intro l cs
  rw [coreRisk_eq]
  have kk := single_key_sum _ _ (kd l) (kbound l cs)
  simp only [Rat.natCast_mul] at kk
  have tt := tbound l cs
  change _ ≤ (4*((cfg l).m : Rat))*kd l + tag l + col l + bday l
  exact Rat.add_le_add_right.mpr (Rat.add_le_add_right.mpr
    (Rat.le_trans (Rat.add_le_add_right.mpr kk) (Rat.add_le_add_left.mpr tt)))

end Shark.EndToEnd
