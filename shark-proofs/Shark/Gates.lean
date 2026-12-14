import Shark.Loops

/-! The gates the model's functions are built from, and the circuit rules that
    use them.

    One unit (`v 0`) is charged for: ring operations on tags and words, label
    comparison, Boolean operations, a multiplexer on a label, word or address,
    comparing an address with a fixed one, the label embedding, each
    point-function algorithm, selecting a packet's plaintext from a share
    view, joining a packet's words, and one call of a wire simulator.

    Building a record from its fields and reading a field back are gates too
    and are charged the same unit. No gate is asked for at cost zero: the only
    free operations are the circuit type's own composition, pairing,
    projections, constants and bundles. `Gates` and `SimOps` collect what a
    basis must offer. -/
namespace Shark.Circuits
open StashDPF (Scheme Tag Word)

/-- Size variables: `v 1` bounds the number of slots, `v 2` the number of
    blocks, `v 3` the number of extra payload words. -/
class DimM (v : Nat → Nat) (m : Nat) : Prop where le : m ≤ v 1
class DimN (v : Nat → Nat) (n : Nat) : Prop where le : n ≤ v 2
class DimD (v : Nat → Nat) (d : Nat) : Prop where le : d ≤ v 3

class TagOps (base : Basis) (v : Nat → Nat) (p : Nat) : Prop where
  add : base.Has (fun x : Tag p × Tag p => x.1 + x.2) (v 0)
  sub : base.Has (fun x : Tag p × Tag p => x.1 - x.2) (v 0)
  mul : base.Has (fun x : Tag p × Tag p => x.1 * x.2) (v 0)
  neg : base.Has (fun x : Tag p => -x) (v 0)

class WordOps (base : Basis) (v : Nat → Nat) (w : Nat) : Prop where
  add : base.Has (fun x : Word w × Word w => x.1 + x.2) (v 0)
  sub : base.Has (fun x : Word w × Word w => x.1 - x.2) (v 0)
  mul : base.Has (fun x : Word w × Word w => x.1 * x.2) (v 0)
  neg : base.Has (fun x : Word w => -x) (v 0)

/-- Comparing two labels. -/
class EqOps (base : Basis) (v : Nat → Nat) (G : Type) [Shape G] [DecidableEq G] : Prop where
  beq : base.Has (fun x : G × G => x.1 == x.2) (v 0)

class BoolOps (base : Basis) (v : Nat → Nat) : Prop where
  or : base.Has (fun x : Bool × Bool => x.1 || x.2) (v 0)
  and : base.Has (fun x : Bool × Bool => x.1 && x.2) (v 0)
  not : base.Has (fun x : Bool => !x) (v 0)

/-- Reading the field `f` of a record held on a wire. -/
class Reads (base : Basis) (v : Nat → Nat) {S F : Type} [Shape S] [Shape F] (f : S → F) : Prop where
  has : base.Has f (v 0)

/-- Choosing between two values of one type by a computed bit. -/
class MuxOps (base : Basis) (v : Nat → Nat) (X : Type) [Shape X] : Prop where
  mux : base.Has (fun x : Bool × X × X => bif x.1 then x.2.1 else x.2.2) (v 0)

/-- The public embedding of labels into the tag ring. -/
class LabelOps (base : Basis) (v : Nat → Nat) {G : Type} [Shape G] {p : Nat} (f : G → Tag p) : Prop where
  gate : base.Has f (v 0)

/-- Comparing an address on a wire with a fixed address. -/
class AddrOps (base : Basis) (v : Nat → Nat) (n m : Nat) : Prop where
  is : ∀ a : Addr n m, base.Has (fun o : Option (Addr n m) => decide (o = some a)) (v 0)
  eq : ∀ a : Addr n m, base.Has (fun b : Addr n m => decide (b = a)) (v 0)

/-- Reading the generation coins of one lane from a wire. -/
class LaneOps (base : Basis) (v : Nat → Nat) (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w)) : Prop where
  coin : ∀ j : StashDPF.Lane, base.Has (fun f : (j : StashDPF.Lane) → j.Coin T W => f j) (v 0)

/-- What a party's record of one request shows of a client packet. For a data
    server this selects from its own share view. For the shuffler it selects
    from a colluding client's view, if there is one. -/
class PortOps (base : Basis) (v : Nat → Nat) (k w : Nat) : Prop where
  data : ∀ msg, base.Has (fun sv : ShareView k w => Channels.packetPort sv msg) (v 0)
  client : ∀ msg, base.Has (fun o : Option (ShareClientView k w) =>
    o.map (fun c => PrimitiveBoundary.clientPlain c msg)) (v 0)

/-- Joining the visible words of one packet into its packed plaintext. -/
class VisibleOps (base : Basis) (v : Nat → Nat) {w d bw : Nat} (k : Nat)
    (pack : PackedFrames.Pack w d bw) : Prop where
  visible : base.Has (fun x : Option (Channels.Plain k w) × (Fin d → Option (Channels.Plain k w)) =>
    PackedFrames.visible pack x.1 x.2) (v 0)

/-- One call of the Gold or transport wire simulator, with its coin fixed. -/
class SimOps (base : Basis) (v : Nat → Nat)
    (S : PrimitiveBoundary.Simulator m k p w H GW TW Coin) [Shape H] [Shape GW] [Shape TW] : Prop where
  gold : ∀ j c, base.Has (fun x : Channels.GoldPort m k p × PrimitiveBoundary.History m GW TW =>
    S.gold j x.1 x.2 c) (v 0)
  packet : ∀ i j c, base.Has (fun x : H × Option (Channels.Plain k w) ×
      PrimitiveBoundary.History m GW TW => S.packet i j x.1 x.2.1 x.2.2 c) (v 0)

/-- Tagging a simulated wire with its position in the schedule, and putting
    the list of simulated wires in schedule order. -/
class WireOps (base : Basis) (v : Nat → Nat) (m : Nat) (GW TW : Type) [Shape GW] [Shape TW] : Prop where
  gold : ∀ j, base.Has (fun x : GW => PrimitiveBoundary.Wire.gold (m := m) (TW := TW) j x) (v 0)
  packet : ∀ i j, base.Has (fun x : TW => PrimitiveBoundary.Wire.packet (m := m) (GW := GW) i j x) (v 0)
  reverse : base.Has (fun x : List (PrimitiveBoundary.Wire m GW TW) => x.reverse) (v 0)

/-- One point function's algorithms. -/
class SchemeOps (base : Basis) (v : Nat → Nat) {X Y : Type} [Shape X] [Shape Y]
    [DecidableEq X] [Add Y] [OfNat Y 0]
    [OfNat Y 1] (S : Scheme X Y) : Prop where
  left : base.Has (fun x : S.Key × X => S.left x.1 x.2) (v 0)
  right : base.Has (fun x : S.Key × X => S.right x.1 x.2) (v 0)
  gen : base.Has (fun x : X × S.Coins => S.gen x.1 x.2) (v 0)

/-- Record constructors of the stash-lookup transcript. -/
class DPFWiring (base : Basis) (v : Nat → Nat) (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w)) :
    Prop where
  evaluator : base.Has (fun x : (Tag p × Tag p) × Tag p × StashDPF.Keys T W × StashDPF.Answer p w =>
    StashDPF.Evaluator.mk (T := T) (W := W) x.1 x.2.1 x.2.2.1 x.2.2.2) (v 0)
  generator : base.Has (fun x : (Tag p × Tag p) × StashDPF.Seeds T W ×
      (StashDPF.Keys T W × StashDPF.Keys T W) =>
    StashDPF.Generator.mk (T := T) (W := W) x.1 x.2.1 x.2.2) (v 0)
  wireView : base.Has (fun x : StashDPF.Party × (Tag p × Tag p) × List (StashDPF.LocalRow p w) ×
      StashDPF.Generator T W × StashDPF.Evaluator T W × StashDPF.Evaluator T W ×
      StashDPF.Handoff w × Option (StashDPF.Answer p w) =>
    StashDPF.WireView.mk x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1
      x.2.2.2.2.2.2.2) (v 0)
  dataSlot : ∀ {k : Nat}, base.Has (fun x : BitVec k × Tag p × Tag p × RSSWire.View (Tag p) ×
      RSSWire.View (Word w) × StashDPF.WireView T W × ArithmeticWire.SelectorWire (Tag p) ×
      ArithmeticWire.SelectorWire (Tag p) × (ArithmeticWire.GateWire (Word w) × ShareView k w) =>
    AppendixB.DataSlot.mk (T := T) (W := W) x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
      x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2) (v 0)
  wordSlot : ∀ {k : Nat}, base.Has (fun x : RSSWire.View (Word w) × StashDPF.WireView T W ×
      (ArithmeticWire.GateWire (Word w) × ShareView k w) =>
    VectorEpoch.Slot.mk (T := T) (W := W) x.1 x.2.1 x.2.2) (v 0)
  slotQuery : ∀ {k : Nat}, base.Has (fun x : AppendixB.DataSlot T W k => x.query) (v 0)
  slotDbTag : ∀ {k : Nat}, base.Has (fun x : AppendixB.DataSlot T W k => x.dbTag) (v 0)
  slotStashTag : ∀ {k : Nat}, base.Has (fun x : AppendixB.DataSlot T W k => x.stashTag) (v 0)
  slotOutput : ∀ {k : Nat}, base.Has (fun x : AppendixB.DataSlot T W k => x.output) (v 0)
  wordReply : ∀ {k : Nat}, base.Has (fun x : VectorEpoch.Slot T W k => x.reply) (v 0)

/-- Bundles over the model's small index types, from one value per index. -/
def partyFn {A : Type} (a b c : A) : StashDPF.Party → A
  | .dealer => a | .one => b | .two => c

/-- Record constructors that do not mention the point functions. -/
class Wiring (base : Basis) (v : Nat → Nat) : Prop where
  some : ∀ {A : Type} [Shape A], base.Has (fun x : A => Option.some x) (v 0)
  answer : ∀ {p w : Nat}, base.Has (fun x : Tag p × Word w × Word w =>
    StashDPF.Answer.mk x.1 x.2.1 x.2.2) (v 0)
  handoffDealer : ∀ {w : Nat}, base.Has (fun x : Word w × Word w × Word w =>
    StashDPF.Handoff.dealer x.1 x.2.1 x.2.2) (v 0)
  handoffData : ∀ {w : Nat}, base.Has (fun x : Word w => StashDPF.Handoff.data x) (v 0)
  cons : ∀ {A : Type} [Shape A], base.Has (fun x : A × List A => x.1 :: x.2) (v 0)
  gateWire : ∀ {R : Type} [Shape R], base.Has (fun x : ArithmeticWire.Pair R × ArithmeticWire.Pair R × R ×
      ArithmeticWire.Pair R × ArithmeticWire.Pair R × ArithmeticWire.Pair R × R =>
    ArithmeticWire.GateWire.mk x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
      x.2.2.2.2.2.2) (v 0)
  selector : ∀ {R : Type} [Shape R], base.Has (fun x : ArithmeticWire.GateWire R ×
      ArithmeticWire.GateWire R × R × R =>
    ArithmeticWire.SelectorWire.mk x.1 x.2.1 x.2.2.1 x.2.2.2) (v 0)
  rssView : ∀ {R : Type} [Shape R], base.Has (fun x : R × R × R × R × R =>
    RSSWire.View.mk x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) (v 0)
  shareView : ∀ {q b : Nat}, base.Has (fun x : ShareServerView q b × Option (ShareClientView q b) =>
    ShareView.mk x.1 x.2) (v 0)
  serverFirst : ∀ {q b : Nat}, base.Has (fun x : BitVec q × BitVec b × BitVec b × BitVec b =>
    ShareServerView.first x.1 x.2.1 x.2.2.1 x.2.2.2) (v 0)
  serverSecond : ∀ {q b : Nat}, base.Has (fun x : BitVec q × BitVec b × BitVec b × BitVec b =>
    ShareServerView.second x.1 x.2.1 x.2.2.1 x.2.2.2) (v 0)
  clientView : ∀ {q b : Nat}, base.Has (fun x : BitVec q × BitVec q × BitVec q × BitVec q ×
      BitVec b × BitVec b × BitVec b =>
    ShareClientView.mk x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2) (v 0)
  setupKeys : ∀ {n m p w : Nat},
    base.Has (fun x : AppendixB.DataSetup n m p w => x.localKeys) (v 0)
  setupDummy : ∀ {n m p w : Nat},
    base.Has (fun x : AppendixB.DataSetup n m p w => x.stashDummy) (v 0)
  edges : ∀ {R : Type} [Shape R], base.Has (fun x : R × R × R => RSSWire.Edges.mk x.1 x.2.1 x.2.2) (v 0)
  partyFn : ∀ {A : Type} [Shape A], base.Has (fun x : A × A × A => partyFn x.1 x.2.1 x.2.2) (v 0)
  dealerWire : ∀ {R : Type} [Shape R] {k b : Nat}, base.Has (fun x : ArithmeticWire.TagTriples R × R ×
      ArithmeticWire.Triple (ArithmeticWire.W b) × Option (ShareClientView k b) =>
    ArithmeticWire.DealerView.mk x.1 x.2.1 x.2.2.1 x.2.2.2) (v 0)
  dealerClient : ∀ {R : Type} [Shape R] {k b : Nat},
    base.Has (fun x : ArithmeticWire.DealerView R k b => x.client) (v 0)
  sumElim : ∀ {A B C : Type} [Shape C], base.Has (fun x : (A → C) × (B → C) => Sum.elim x.1 x.2) (v 0)
  goldData : ∀ {m k p : Nat}, base.Has (fun x : Tag p × Channels.LocalArgument m k × Tag p =>
    Channels.GoldPort.data x.1 x.2.1 x.2.2) (v 0)
  argQuery : ∀ {m k : Nat}, base.Has (fun x : BitVec k => Channels.LocalArgument.query (m := m) x) (v 0)
  dataView : ∀ {n m : Nat} {T : Type} [Shape T], base.Has (fun x : Tags.Table n m T ×
      (Fin m → T × Option (Addr n m) × T) => TagSetup.DataView.mk x.1 x.2) (v 0)
  dealerView : ∀ {n m : Nat} {T K : Type} [Shape T] [Shape K], base.Has (fun x : K × Layout n m × Tags.Table n m T ×
      (Fin m → T) => TagSetup.DealerView.mk x.1 x.2.1 x.2.2.1 x.2.2.2) (v 0)

namespace PComp
variable {base : Basis} {v : Nat → Nat}
variable {Y B : Type} [Shape Y] [Shape B]

theorem gate1 {A : Type} [Shape A] {g : A → B} {a : Y → A} (h : base.Has g (v 0)) (ha : PComp base v R a) :
    PComp base v (R.add (.var 0)) (fun y => g (a y)) := gate h ha

theorem sideCases {f : Beaver.Side → Y → B} (h1 : PComp base v R (f .first))
    (h2 : PComp base v Q (f .second)) (x : Beaver.Side) : PComp base v (R.add Q) (f x) := by
  cases x
  · exact h1.weaken Q
  · exact h2.weaken' R

theorem partyCases {f : StashDPF.Party → Y → B} (h1 : PComp base v R1 (f .dealer))
    (h2 : PComp base v R2 (f .one)) (h3 : PComp base v R3 (f .two)) (x : StashDPF.Party) :
    PComp base v (R1.add (R2.add R3)) (f x) := by
  cases x
  · exact h1.weaken _
  · exact (h2.weaken R3).weaken' R1
  · exact (h3.weaken' R2).weaken' R1

theorem laneCases {f : StashDPF.Lane → Y → B} (h1 : PComp base v R1 (f .leftTag))
    (h2 : PComp base v R2 (f .leftWord)) (h3 : PComp base v R3 (f .rightTag))
    (h4 : PComp base v R4 (f .rightWord)) (x : StashDPF.Lane) :
    PComp base v (R1.add (R2.add (R3.add R4))) (f x) := by
  cases x
  · exact h1.weaken _
  · exact (h2.weaken _).weaken' R1
  · exact ((h3.weaken R4).weaken' R2).weaken' R1
  · exact ((h4.weaken' R3).weaken' R2).weaken' R1

/-- The same analysis when the input type itself depends on the lane, as it
    does for a challenged key. -/
theorem laneCasesDep {Y : StashDPF.Lane → Type} [∀ l, Shape (Y l)]
    {f : (l : StashDPF.Lane) → Y l → B}
    (h1 : PComp base v R1 (f .leftTag)) (h2 : PComp base v R2 (f .leftWord))
    (h3 : PComp base v R3 (f .rightTag)) (h4 : PComp base v R4 (f .rightWord))
    (x : StashDPF.Lane) : PComp base v (R1.add (R2.add (R3.add R4))) (f x) := by
  cases x
  · exact h1.weaken _
  · exact (h2.weaken _).weaken' R1
  · exact ((h3.weaken R4).weaken' R2).weaken' R1
  · exact ((h4.weaken' R3).weaken' R2).weaken' R1

theorem siteCases {f : PrimitiveBoundary.Site m → Y → B}
    (h1 : ∀ j, PComp base v R (f (.gold j))) (h2 : ∀ i j, PComp base v Q (f (.packet i j)))
    (x : PrimitiveBoundary.Site m) : PComp base v (R.add Q) (f x) := by
  cases x with
  | gold j => exact (h1 j).weaken Q
  | packet i j => exact (h2 i j).weaken' R

theorem goldCallCases {f : Channels.GoldCall m → Y → B} (h1 : ∀ i, PComp base v R1 (f (.db i)))
    (h2 : ∀ i, PComp base v R2 (f (.stash i))) (h3 : ∀ i, PComp base v R3 (f (.pad i)))
    (x : Channels.GoldCall m) : PComp base v (R1.add (R2.add R3)) (f x) := by
  cases x with
  | db i => exact (h1 i).weaken _
  | stash i => exact ((h2 i).weaken R3).weaken' R1
  | pad i => exact ((h3 i).weaken' R2).weaken' R1

theorem packetCases {f : Channels.Packet → Y → B} (h1 : ∀ s, PComp base v R (f (.query s)))
    (h2 : ∀ s, PComp base v Q (f (.reply s))) (x : Channels.Packet) :
    PComp base v (R.add Q) (f x) := by
  cases x with
  | query s => exact (h1 s).weaken Q
  | reply s => exact (h2 s).weaken' R

theorem read {S F : Type} [Shape S] [Shape F] {f : S → F} [Reads base v f] {a : Y → S} (h : PComp base v R a) :
    PComp base v (R.add (.var 0)) (fun y => f (a y)) :=
  gate Reads.has h

theorem laneRead {T : Scheme (Tag p) (Tag p)} {W : Scheme (Tag p) (Word w)} [LaneOps base v T W]
    {c : Y → (j : StashDPF.Lane) → j.Coin T W} {j : StashDPF.Lane} (h : PComp base v R c) :
    PComp base v (R.add (.var 0)) (fun y => c y j) :=
  gate (LaneOps.coin j) h

theorem portData [PortOps base v k w] {sv : Y → ShareView k w} {msg : Channels.Packet}
    (h : PComp base v R sv) :
    PComp base v (R.add (.var 0)) (fun y => Channels.packetPort (sv y) msg) :=
  gate (PortOps.data msg) h

theorem portClient [PortOps base v k w] {o : Y → Option (ShareClientView k w)}
    {msg : Channels.Packet} (h : PComp base v R o) :
    PComp base v (R.add (.var 0))
      (fun y => (o y).map (fun c => PrimitiveBoundary.clientPlain c msg)) :=
  gate (PortOps.client msg) h

theorem visible {pack : PackedFrames.Pack w d bw} [VisibleOps base v k pack]
    {a : Y → Option (Channels.Plain k w)} {b : Y → Fin d → Option (Channels.Plain k w)}
    (ha : PComp base v Ra a) (hb : PComp base v Rb b) :
    PComp base v ((Ra.add Rb).add (.var 0)) (fun y => PackedFrames.visible pack (a y) (b y)) :=
  gate VisibleOps.visible (ha.pair hb)

theorem simGold {S : PrimitiveBoundary.Simulator m k p w H GW TW Coin}
    [Shape H] [Shape GW] [Shape TW] [SimOps base v S]
    {port : Y → Channels.GoldPort m k p} {hist : Y → PrimitiveBoundary.History m GW TW}
    {j : Channels.GoldCall m} {c : Coin} (hp : PComp base v R port) (hh : PComp base v Q hist) :
    PComp base v ((R.add Q).add (.var 0)) (fun y => S.gold j (port y) (hist y) c) :=
  gate (SimOps.gold j c) (hp.pair hh)

theorem simPacket {S : PrimitiveBoundary.Simulator m k p w H GW TW Coin}
    [Shape H] [Shape GW] [Shape TW] [SimOps base v S]
    {hd : Y → H} {pl : Y → Option (Channels.Plain k w)}
    {hist : Y → PrimitiveBoundary.History m GW TW} {i : Fin m} {j : Channels.Packet} {c : Coin}
    (h1 : PComp base v R1 hd) (h2 : PComp base v R2 pl) (h3 : PComp base v R3 hist) :
    PComp base v ((R1.add (R2.add R3)).add (.var 0)) (fun y => S.packet i j (hd y) (pl y) (hist y) c) :=
  gate (SimOps.packet i j c) (h1.pair (h2.pair h3))

theorem addrIs [AddrOps base v n m] {o : Y → Option (Addr n m)} {a : Addr n m}
    (h : PComp base v R o) : PComp base v (R.add (.var 0)) (fun y => decide (o y = some a)) :=
  gate (AddrOps.is a) h

/-- Bundles over the model's three dimensions. -/
theorem piM [DimM v m] {f : Y → Fin m → B} (h : ∀ i, PComp base v R (fun y => f y i)) :
    PComp base v ((Poly.var 1).mul R) f := pi 1 DimM.le h
theorem piN [DimN v n] {f : Y → Fin n → B} (h : ∀ i, PComp base v R (fun y => f y i)) :
    PComp base v ((Poly.var 2).mul R) f := pi 2 DimN.le h
theorem piD [DimD v d] {f : Y → Fin d → B} (h : ∀ i, PComp base v R (fun y => f y i)) :
    PComp base v ((Poly.var 3).mul R) f := pi 3 DimD.le h

/-- A bundle over all addresses is one over blocks joined with one over slots. -/
theorem piAddr [Wiring base v] [DimN v n] [DimM v m] {f : Y → Addr n m → B}
    (h1 : ∀ i, PComp base v R (fun y => f y (.inl i)))
    (h2 : ∀ j, PComp base v Q (fun y => f y (.inr j))) :
    PComp base v ((((Poly.var 2).mul R).add ((Poly.var 1).mul Q)).add (.var 0)) f := by
  have e : f = fun y => Sum.elim (fun i => f y (.inl i)) (fun j => f y (.inr j)) := by
    funext y a
    cases a <;> rfl
  rw [e]
  exact gate2 Wiring.sumElim (piN h1) (piM h2)

/-- Bundles over the model's small index types. -/
theorem piParty [Wiring base v] {f : Y → StashDPF.Party → B}
    (h1 : PComp base v R1 (fun y => f y .dealer)) (h2 : PComp base v R2 (fun y => f y .one))
    (h3 : PComp base v R3 (fun y => f y .two)) :
    PComp base v ((R1.add (R2.add R3)).add (.var 0)) f := by
  have e : f = fun y => partyFn (f y .dealer) (f y .one) (f y .two) := by
    funext y s
    cases s <;> rfl
  rw [e]
  exact gate3 Wiring.partyFn h1 h2 h3

/-- A list built by applying a computed function to each entry of a fixed list. -/
theorem listMap [Wiring base v] {I : Type} {L : List I} {P : Poly} [LenLe v L P] {f : Y → I → B}
    (h : ∀ i, PComp base v S (fun y => f y i)) :
    PComp base v ((Poly.const 0).add (P.mul (((((Poly.const 0).add S).add (.const 0)).add (.var 0)))))
      (fun y => L.map (f y)) := by
  have e : (fun y => L.map (f y)) = fun y => L.foldr (fun i r => f y i :: r) [] := by
    funext y
    induction L with
    | nil => rfl
    | cons a as ih => simp [List.foldr_cons]
  rw [e]
  exact foldr (L := L) (init := fun _ => []) (step := fun y i r => f y i :: r) (const _)
    (fun i => gate2 Wiring.cons (then_ (fst ident) (h i)) (snd ident))

end PComp

theorem prior_length_le (i : Fin m) : (GetCorrect.prior i).length ≤ m := by
  have h := List.length_filter_le (fun j : Fin m => decide (j < i)) (List.finRange m)
  simpa [GetCorrect.prior] using h

/-- The stash scan as a loop with one running triple. -/
theorem scan_foldr (ft : Tag p → Tag p) (fw : Tag p → Word w) (rows : List (Tag p × Word w)) :
    StashDPF.scan ft fw rows =
      ⟨(rows.foldr (fun r acc => (ft r.1 + acc.1, fw r.1 + acc.2.1, fw r.1 * r.2 + acc.2.2))
          ((0 : Tag p), (0 : Word w), (0 : Word w))).1,
       (rows.foldr (fun r acc => (ft r.1 + acc.1, fw r.1 + acc.2.1, fw r.1 * r.2 + acc.2.2))
          ((0 : Tag p), (0 : Word w), (0 : Word w))).2.1,
       (rows.foldr (fun r acc => (ft r.1 + acc.1, fw r.1 + acc.2.1, fw r.1 * r.2 + acc.2.2))
          ((0 : Tag p), (0 : Word w), (0 : Word w))).2.2⟩ := by
  induction rows with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨l, x⟩
    simp only [StashDPF.scan, StashDPF.plus, ih, List.foldr_cons]

comp_opaque Shark.StashDPF.scan Shark.TagSetup.collides Shark.TagSetup.dataReal
  Shark.TagSetup.dealerReal Shark.PackedFrames.visible Shark.PrimitiveBoundary.decode
  Shark.Channels.packetPort

macro_rules | `(tactic| comp_side) => `(tactic| exact DimM.le)
macro_rules | `(tactic| comp_side) => `(tactic| exact DimN.le)
macro_rules | `(tactic| comp_side) => `(tactic| exact DimD.le)
instance {v : Nat → Nat} {m : Nat} [DimM v m] (i : Fin m) : LenLe v (GetCorrect.prior i) (.var 1) :=
  ⟨Nat.le_trans (prior_length_le i) DimM.le⟩

instance {v : Nat → Nat} {m : Nat} [DimM v m] : LenLe v (List.finRange m) (.var 1) :=
  ⟨by simp only [List.length_finRange, Poly.eval]; exact DimM.le⟩

instance {v : Nat → Nat} {n m : Nat} [DimN v n] [DimM v m] :
    LenLe v (TagSetup.addresses n m) ((Poly.var 2).add (.var 1)) :=
  ⟨by simpa [TagSetup.addresses, Poly.eval] using
    Nat.add_le_add (DimN.le : n ≤ v 2) (DimM.le : m ≤ v 1)⟩

namespace PComp
variable {base : Basis} {v : Nat → Nat}
variable {Y B : Type} [Shape Y] [Shape B]

/-- Reading a table held on wires at an address held on a wire: compare the
    address with each position and keep the matching entry. -/
theorem addrRead [AddrOps base v n m] [MuxOps base v B] [DimN v n] [DimM v m] [Nonempty B]
    {f : Y → Addr n m → B} {a : Y → Addr n m} (hf : PComp base v Rf f) (ha : PComp base v Ra a) :
    PComp base v ((Rf.add Ra).add (((Poly.var 2).add (.var 1)).mul ((Poly.var 0).add (.var 0))))
      (fun y => f y (a y)) := by
  let d : B := Classical.ofNonempty
  have key : ∀ (g : Addr n m → B) (c : Addr n m) (L : List (Addr n m)), c ∈ L →
      L.foldr (fun b r => bif decide (c = b) then g b else r) d = g c := by
    intro g c L
    induction L with
    | nil => intro h; exact absurd h List.not_mem_nil
    | cons b bs ih =>
      intro h
      rw [List.foldr_cons]
      by_cases e : c = b
      · subst e; simp
      · rcases List.mem_cons.mp h with h' | h'
        · exact absurd h' e
        · rw [ih h']; simp [e]
  have e : (fun y => f y (a y)) = fun y => (fun z : (Y × (Addr n m → B)) × Addr n m =>
      (TagSetup.addresses n m).foldr (fun b r => bif decide (z.2 = b) then z.1.2 b else r) d)
      ((y, f y), a y) := by
    funext y
    exact (key (f y) (a y) _ (TagSetup.mem_addresses _)).symm
  rw [e]
  have loop := foldr (base := base) (v := v) (L := TagSetup.addresses n m)
    (init := fun _ : (Y × (Addr n m → B)) × Addr n m => d)
    (step := fun z b r => bif decide (z.2 = b) then z.1.2 b else r) (const _)
    (fun b => gate3 MuxOps.mux (gate (AddrOps.eq b) (snd (fst ident)))
      (app b (snd (fst (fst ident)))) (snd ident))
  exact (then_ (pair (pair ident hf) ha) loop).le
    (by simp only [Poly.eval, Nat.zero_add, Nat.add_zero]; omega)

end PComp

macro_rules
  | `(tactic| comp_at List.foldr) => `(tactic| first
      | simp -zeta only [AppendixB.earlier, StashDPF.rowSlice, StashDPF.clearRows,
          StashDPF.localRows, RawEpoch.prevRows, DealerEpoch.rows, List.foldr_map, List.map_map, Function.comp_def]
      | apply PComp.foldr)
macro_rules | `(tactic| comp_at Shark.StashDPF.scan) => `(tactic| simp -zeta only [scan_foldr])
macro_rules
  | `(tactic| comp_casesplit Shark.Beaver.Side $x) => `(tactic| comp_split PComp.sideCases $x)
macro_rules
  | `(tactic| comp_casesplit Shark.StashDPF.Party $x) => `(tactic| comp_split PComp.partyCases $x)
macro_rules
  | `(tactic| comp_casesplit Shark.StashDPF.Lane $x) => `(tactic| comp_split PComp.laneCases $x)
macro_rules
  | `(tactic| comp_at Shark.TagSetup.collides) => `(tactic| simp -zeta only [collides_foldr])
instance {v : Nat → Nat} {m : Nat} [DimM v m] :
    LenLe v (PrimitiveBoundary.schedule m) ((Poly.const 7).mul (.var 1)) :=
  ⟨by rw [PrimitiveBoundary.schedule_length]; exact Nat.mul_le_mul_left 7 DimM.le⟩

instance {v : Nat → Nat} {d : Nat} [DimD v d] : LenLe v (List.finRange d) (.var 3) :=
  ⟨by simp only [List.length_finRange, Poly.eval]; exact DimD.le⟩

macro_rules
  | `(tactic| comp_at Shark.TagSetup.dataReal) =>
    `(tactic| simp -zeta only [TagSetup.dataReal_eq])
macro_rules
  | `(tactic| comp_at Shark.TagSetup.dealerReal) =>
    `(tactic| simp -zeta only [TagSetup.dealerReal_eq])
macro_rules
  | `(tactic| comp_at Shark.PackedFrames.visible) => `(tactic| apply PComp.visible)
macro_rules
  | `(tactic| comp_at Shark.Channels.packetPort) => `(tactic| apply PComp.portData)
macro_rules | `(tactic| comp_at Option.map) => `(tactic| apply PComp.portClient)
macro_rules
  | `(tactic| comp_at Shark.AppendixB.DataSetup.localKeys) =>
    `(tactic| apply PComp.gate1 Wiring.setupKeys)
macro_rules
  | `(tactic| comp_at Shark.AppendixB.DataSetup.stashDummy) =>
    `(tactic| apply PComp.gate1 Wiring.setupDummy)
macro_rules
  | `(tactic| comp_at Shark.AppendixB.DataSlot.query) =>
    `(tactic| apply PComp.gate1 DPFWiring.slotQuery)
macro_rules
  | `(tactic| comp_at Shark.AppendixB.DataSlot.dbTag) =>
    `(tactic| apply PComp.gate1 DPFWiring.slotDbTag)
macro_rules
  | `(tactic| comp_at Shark.AppendixB.DataSlot.stashTag) =>
    `(tactic| apply PComp.gate1 DPFWiring.slotStashTag)
macro_rules
  | `(tactic| comp_at Shark.AppendixB.DataSlot.output) =>
    `(tactic| apply PComp.gate1 DPFWiring.slotOutput)
macro_rules
  | `(tactic| comp_at Shark.VectorEpoch.Slot.reply) =>
    `(tactic| apply PComp.gate1 DPFWiring.wordReply)
macro_rules
  | `(tactic| comp_at Shark.ArithmeticWire.DealerView.client) =>
    `(tactic| apply PComp.gate1 Wiring.dealerClient)
macro_rules
  | `(tactic| comp_at Shark.PrimitiveBoundary.decode) =>
    `(tactic| simp -zeta only [PrimitiveBoundary.decode_foldr])
macro_rules | `(tactic| comp_read) => `(tactic| apply PComp.addrRead)
macro_rules | `(tactic| comp_read) => `(tactic| apply PComp.laneRead)
macro_rules | `(tactic| comp_read) => `(tactic| apply PComp.read)
macro_rules | `(tactic| comp_at List.any) => `(tactic| simp -zeta only [any_foldr])
macro_rules | `(tactic| comp_at List.all) => `(tactic| simp -zeta only [all_foldr])
macro_rules | `(tactic| comp_at List.find?) => `(tactic| simp -zeta only [find_foldr])
macro_rules | `(tactic| comp_at Option.elim) => `(tactic| simp -zeta only [addr_elim])
macro_rules | `(tactic| comp_at cond) => `(tactic| apply PComp.gate3 MuxOps.mux)
macro_rules | `(tactic| comp_at Decidable.decide) => `(tactic| apply PComp.addrIs)
macro_rules
  | `(tactic| comp_at Shark.AppendixB.Public.label) => `(tactic| apply PComp.gate1 LabelOps.gate)
macro_rules
  | `(tactic| comp_at Shark.PrimitiveBoundary.Simulator.gold) => `(tactic| apply PComp.simGold)
macro_rules
  | `(tactic| comp_at Shark.PrimitiveBoundary.Simulator.packet) => `(tactic| apply PComp.simPacket)
macro_rules
  | `(tactic| comp_at Shark.PrimitiveBoundary.Wire.gold) =>
    `(tactic| apply PComp.gate1 (WireOps.gold _))
macro_rules
  | `(tactic| comp_at Shark.PrimitiveBoundary.Wire.packet) =>
    `(tactic| apply PComp.gate1 (WireOps.packet _ _))
macro_rules | `(tactic| comp_at List.reverse) => `(tactic| apply PComp.gate1 WireOps.reverse)
macro_rules | `(tactic| comp_at List.cons) => `(tactic| apply PComp.gate2 Wiring.cons)
macro_rules
  | `(tactic| comp_at Shark.Channels.GoldPort.data) => `(tactic| apply PComp.gate3 Wiring.goldData)
macro_rules
  | `(tactic| comp_at Shark.Channels.LocalArgument.query) =>
    `(tactic| apply PComp.gate1 Wiring.argQuery)
macro_rules
  | `(tactic| comp_at Shark.TagSetup.DataView.mk) => `(tactic| apply PComp.gate2 Wiring.dataView)
macro_rules
  | `(tactic| comp_at Shark.TagSetup.DealerView.mk) =>
    `(tactic| apply PComp.gate4 Wiring.dealerView)
macro_rules
  | `(tactic| comp_casesplit Shark.PrimitiveBoundary.Site $x) =>
    `(tactic| comp_split PComp.siteCases $x)
macro_rules
  | `(tactic| comp_casesplit Shark.Channels.GoldCall $x) =>
    `(tactic| comp_split PComp.goldCallCases $x)
macro_rules
  | `(tactic| comp_casesplit Shark.Channels.Packet $x) =>
    `(tactic| comp_split PComp.packetCases $x)
macro_rules
  | `(tactic| comp_at Shark.ArithmeticWire.DealerView.mk) =>
    `(tactic| apply PComp.gate4 Wiring.dealerWire)
macro_rules
  | `(tactic| comp_at Shark.RSSWire.Edges.mk) => `(tactic| apply PComp.gate3 Wiring.edges)
macro_rules | `(tactic| comp_at Bool.or) => `(tactic| apply PComp.gate2 BoolOps.or)
macro_rules | `(tactic| comp_at Bool.and) => `(tactic| apply PComp.gate2 BoolOps.and)
macro_rules | `(tactic| comp_at Bool.not) => `(tactic| apply PComp.gate1 BoolOps.not)
macro_rules | `(tactic| comp_at BEq.beq) => `(tactic| apply PComp.gate2 EqOps.beq)
macro_rules | `(tactic| comp_lam) => `(tactic| apply PComp.piAddr)
macro_rules | `(tactic| comp_lam) => `(tactic| apply PComp.piParty)
macro_rules
  | `(tactic| comp_at List.map) => `(tactic| first
      | simp -zeta only [AppendixB.earlier, StashDPF.rowSlice, StashDPF.clearRows,
          StashDPF.localRows, RawEpoch.prevRows, DealerEpoch.rows, List.map_map, Function.comp_def]
      | apply PComp.listMap)
macro_rules | `(tactic| comp_lam) => `(tactic| apply PComp.piD)
macro_rules | `(tactic| comp_lam) => `(tactic| apply PComp.piN)
macro_rules | `(tactic| comp_lam) => `(tactic| apply PComp.piM)
macro_rules | `(tactic| comp_at HAdd.hAdd) => `(tactic| apply PComp.gate2 WordOps.add)
macro_rules | `(tactic| comp_at HAdd.hAdd) => `(tactic| apply PComp.gate2 TagOps.add)
macro_rules | `(tactic| comp_at HSub.hSub) => `(tactic| apply PComp.gate2 WordOps.sub)
macro_rules | `(tactic| comp_at HSub.hSub) => `(tactic| apply PComp.gate2 TagOps.sub)
macro_rules | `(tactic| comp_at HMul.hMul) => `(tactic| apply PComp.gate2 WordOps.mul)
macro_rules | `(tactic| comp_at HMul.hMul) => `(tactic| apply PComp.gate2 TagOps.mul)
macro_rules | `(tactic| comp_at Neg.neg) => `(tactic| apply PComp.gate1 WordOps.neg)
macro_rules | `(tactic| comp_at Neg.neg) => `(tactic| apply PComp.gate1 TagOps.neg)
macro_rules
  | `(tactic| comp_at Shark.StashDPF.Scheme.left) => `(tactic| apply PComp.gate2 SchemeOps.left)
macro_rules
  | `(tactic| comp_at Shark.StashDPF.Scheme.right) => `(tactic| apply PComp.gate2 SchemeOps.right)
macro_rules
  | `(tactic| comp_at Shark.StashDPF.Scheme.gen) => `(tactic| apply PComp.gate2 SchemeOps.gen)
macro_rules
  | `(tactic| comp_at Shark.StashDPF.Answer.mk) => `(tactic| apply PComp.gate3 Wiring.answer)
macro_rules
  | `(tactic| comp_at Shark.StashDPF.Evaluator.mk) =>
    `(tactic| apply PComp.gate4 DPFWiring.evaluator)
macro_rules
  | `(tactic| comp_at Shark.StashDPF.Generator.mk) =>
    `(tactic| apply PComp.gate3 DPFWiring.generator)
macro_rules
  | `(tactic| comp_at Shark.StashDPF.Handoff.dealer) =>
    `(tactic| apply PComp.gate3 Wiring.handoffDealer)
macro_rules
  | `(tactic| comp_at Shark.StashDPF.Handoff.data) =>
    `(tactic| apply PComp.gate1 Wiring.handoffData)
macro_rules
  | `(tactic| comp_at Shark.StashDPF.WireView.mk) => `(tactic| apply PComp.gate8 DPFWiring.wireView)
macro_rules
  | `(tactic| comp_at Shark.AppendixB.DataSlot.mk) => `(tactic| apply PComp.gate9 DPFWiring.dataSlot)
macro_rules
  | `(tactic| comp_at Shark.VectorEpoch.Slot.mk) => `(tactic| apply PComp.gate3 DPFWiring.wordSlot)
macro_rules | `(tactic| comp_at Option.some) => `(tactic| apply PComp.gate1 Wiring.some)
macro_rules
  | `(tactic| comp_at Shark.ArithmeticWire.GateWire.mk) =>
    `(tactic| apply PComp.gate7 Wiring.gateWire)
macro_rules
  | `(tactic| comp_at Shark.ArithmeticWire.SelectorWire.mk) =>
    `(tactic| apply PComp.gate4 Wiring.selector)
macro_rules
  | `(tactic| comp_at Shark.RSSWire.View.mk) => `(tactic| apply PComp.gate5 Wiring.rssView)
macro_rules | `(tactic| comp_at Shark.ShareView.mk) => `(tactic| apply PComp.gate2 Wiring.shareView)
macro_rules
  | `(tactic| comp_at Shark.ShareServerView.first) => `(tactic| apply PComp.gate4 Wiring.serverFirst)
macro_rules
  | `(tactic| comp_at Shark.ShareServerView.second) =>
    `(tactic| apply PComp.gate4 Wiring.serverSecond)
macro_rules
  | `(tactic| comp_at Shark.ShareClientView.mk) => `(tactic| apply PComp.gate7 Wiring.clientView)

open Lean Meta Elab Term in
/-- `reads_of% base v S`: every field of the record type `S` can be read from a
    wire over `base` at the unit cost `v 0`. Proof fields and fields whose type depends on other
    fields are left out. -/
elab "reads_of% " b:term:max vv:term:max S:term:max : term => do
  let base ← elabTerm b none
  let cost ← elabTerm vv none
  let ty ← instantiateMVars (← whnfR (← elabType S))
  let .const sn us := ty.getAppFn | throwError "reads_of%: a record type is expected"
  let params := ty.getAppArgs
  let mut acc : Option Expr := none
  for f in getStructureFields (← getEnv) sn do
    let proj := mkAppN (.const (sn ++ f) us) params
    let .forallE _ dom cod _ ← whnf (← inferType proj) | continue
    if cod.hasLooseBVars then continue
    if ← isProp cod then continue
    let rd? ← try
        let rd ← mkAppOptM ``Shark.Circuits.Reads #[some base, some cost, some dom, some cod, none, none, some proj]
        check rd
        pure (some rd)
      catch _ => pure none
    let some rd := rd? | continue
    acc := some (match acc with | none => rd | some a => mkAnd a rd)
  return acc.getD (mkConst ``True)

end Shark.Circuits

namespace Shark.EndToEnd
open Circuits

/-- Every gate the model's functions need, for one parameter choice. -/
structure Gates (base : Basis) (v : Nat → Nat) (x : Parameters) : Prop where
  tag : TagOps base v x.p
  word : WordOps base v x.w
  label : EqOps base v x.G
  bool : BoolOps base v
  labelMux : MuxOps base v x.G
  wordMux : MuxOps base v (StashDPF.Word x.w)
  addrMux : MuxOps base v (Option (Addr x.n x.m))
  port : PortOps base v x.k x.w
  visible : VisibleOps base v x.k (pack x)
  labelMap : LabelOps base v x.store.label
  addr : AddrOps base v x.n x.m
  lane : LaneOps base v x.tagDPF x.wordDPF
  wire : WireOps base v x.m x.GoldWire x.PacketWire
  tagScheme : SchemeOps base v x.tagDPF
  wordScheme : SchemeOps base v x.wordDPF
  dpfWiring : DPFWiring base v x.tagDPF x.wordDPF
  wiring : Wiring base v
  dimM : DimM v x.m
  dimN : DimN v x.n
  dimD : DimD v x.d

/-- Make the gates of `g` available to the circuit rules. -/
macro "use_gates " g:ident : tactic => `(tactic|
  (haveI := ($g).tag; haveI := ($g).word; haveI := ($g).label; haveI := ($g).bool;
   haveI := ($g).labelMux; haveI := ($g).wordMux; haveI := ($g).addrMux; haveI := ($g).port;
   haveI := ($g).visible; haveI := ($g).labelMap; haveI := ($g).addr; haveI := ($g).lane;
   haveI := ($g).wire;
   haveI := ($g).tagScheme; haveI := ($g).wordScheme; haveI := ($g).dpfWiring;
   haveI := ($g).wiring; haveI := ($g).dimM; haveI := ($g).dimN; haveI := ($g).dimD))

end Shark.EndToEnd
