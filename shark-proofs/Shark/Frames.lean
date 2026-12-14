import Shark.PrimitiveBoundary
import Shark.RawEpoch
import Shark.DealerEpoch

/-! Inputs for the real Gold and client-transport wire kernels, including
plaintext at honest endpoints. Their permitted outputs to a compromised
endpoint are checked against the very same algebraic execution. -/
namespace Shark.Frames
open PrimitiveBoundary Channels
open StashDPF (Tag Word Scheme)
variable (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w))

def packet (index query : Word k) (raw : Word w × Word w) (mask : Word w) :
    Packet → Plain k w
  | .query .first => .query query
  | .query .second => .query (index-query)
  | .reply .first => .reply (raw.1+mask)
  | .reply .second => .reply (raw.2-mask)

private theorem packet_agrees (s : Beaver.Side) (corrupt : Bool) (index query : Word k)
    (f stash db : Word w × Word w) (mask : Word w) (t : ArithmeticWire.Triple (Word w))
    (msg : Packet) (a : Plain k w) :
    packetPort (ArithmeticWire.wordReal s corrupt index query f stash db mask t).2 msg = some a →
    packet index query (ArithmeticWire.rawWord f stash db t) mask msg = a := by
  cases s <;> cases corrupt <;> cases msg with
  | query toS => cases toS <;> intro h <;> first | exact Option.some.inj h | contradiction
  | reply fromS => cases fromS <;> intro h <;> first | exact Option.some.inj h | contradiction

def asRole : Beaver.Side → ShareRole | .first => .first | .second => .second

structure KeyValues (p : Nat) where
  db : Tag p
  stash : Tag p
  pad : Tag p

variable [DecidableEq G] (f : RawEpoch.Fixed n m k p w G)
def data (s : Beaver.Side) (key : KeyValues p) (t : RawEpoch.Tape T W n m k) :
    PrimitiveBoundary.Frames m k p w :=
  let base := t.1.1.1
  let gold (j : GoldCall m) : GoldFrame m k p := Id.run do
    let (i, value, ownKey, outValue, ownOut) := match j with
      | .db i => (i,key.db,base.setup.localKeys.1,f.pub.label (f.tables.1.1 (.inl (f.trace i))), (base.slot i).dbTag)
      | .stash i => (i,key.stash,base.setup.localKeys.2.1,RawEpoch.wanted f i, (base.slot i).stashTag)
      | .pad i => (i,key.pad,base.setup.localKeys.2.2,f.pub.label (f.tables.1.2 (.inr i)),base.setup.stashDummy i)
    let query := RawEpoch.sharing s (f.pub.encode (f.trace i)) (base.slot i).ownQuery
    let args : LocalArgument m k × LocalArgument m k := match j with
      | .pad slot => (.publicSlot slot,.publicSlot slot)
      | _ => (.query query.1,.query query.2)
    return ⟨RawEpoch.sharing s value ownKey,args,RawEpoch.sharing s outValue ownOut⟩
  let plaintext i :=
    let x := RawEpoch.inputs f T W s t.1.1 i (t.1.2 i)
    packet x.index x.query (ArithmeticWire.rawWord x.flagWord x.stashBlock x.dbBlock (t.2 i).2) x.mask
  ⟨gold,plaintext⟩

theorem data_consistent (s : Beaver.Side) (key : KeyValues p) (t : RawEpoch.Tape T W n m k)
    (headers : Fin m → Packet → H) :
    Consistent (asRole s) (data T W f s key t) (dataPorts T W headers (RawEpoch.raw f T W s t)) := by
  constructor
  · intro j; cases s <;> cases j <;> rfl
  · intro i msg a h
    exact packet_agrees s _ _ _ _ _ _ _ _ msg a h

def dealer (pub : AppendixB.Public n k w p G) (dbLabels stashLabels : Addr n m → G)
    (layout : Layout n m) (q : Trace n m) (splits : DealerEpoch.Splits n m p w)
    (keyShares : KeyValues p × KeyValues p) (t : AppendixB.DealerCoins T W m k) :
    PrimitiveBoundary.Frames m k p w :=
  let gold (j : GoldCall m) : GoldFrame m k p := Id.run do
    let (i, keys, value, first) := match j with
      | .db i => (i, (keyShares.1.db,keyShares.2.db),pub.label (dbLabels (.inl (q i))),splits.dbTag i)
      | .stash i => (i,(keyShares.1.stash,keyShares.2.stash),pub.label (stashLabels (.inl (q i))),splits.stashTag i)
      | .pad i => (i,(keyShares.1.pad,keyShares.2.pad),pub.label (stashLabels (.inr i)),splits.stashDummy i)
    let args : LocalArgument m k × LocalArgument m k := match j with
      | .pad slot => (.publicSlot slot,.publicSlot slot)
      | _ => (.query (t.slots i).query,.query (pub.encode (q i) - (t.slots i).query))
    return freshFrame keys args value first
  let plaintext i :=
    let a := DealerEpoch.answers T W pub stashLabels layout q splits t.slots i (t.dpf i)
    let y := DealerEpoch.fetchedShares pub layout q splits i
    packet (pub.encode (q i)) (t.slots i).query (ArithmeticWire.rawWord (a.1.flagWord,a.2.flagWord)
      (a.1.block,a.2.block) y (t.slots i).word) (t.slots i).maskedReply
  ⟨gold,plaintext⟩

omit [DecidableEq G] in
theorem dealer_consistent (pub : AppendixB.Public n k w p G) (dbLabels stashLabels : Addr n m → G)
    (layout : Layout n m) (q : Trace n m) (splits : DealerEpoch.Splits n m p w) (d : D)
    (C : Fin m → Bool) (keyShares : KeyValues p × KeyValues p)
    (t : AppendixB.DealerCoins T W m k) (headers : Fin m → Packet → H) :
    Consistent .shuffler (dealer T W pub dbLabels stashLabels layout q splits keyShares t)
      (dealerPorts T W headers (DealerEpoch.run T W pub dbLabels stashLabels layout q splits d C t)) := by
  constructor
  · intro; rfl
  · intro i msg a h
    cases hc : C i
    · simp [dealerPorts,DealerEpoch.run,ArithmeticWire.dealerReal,hc] at h
    · cases msg with
      | query side =>
        cases side <;> simp [dealerPorts,DealerEpoch.run,ArithmeticWire.dealerReal,hc] at h <;> exact h
      | reply side =>
        cases side <;> simp [dealerPorts,DealerEpoch.run,ArithmeticWire.dealerReal,hc] at h <;> exact h


/-- Sample fresh *first* additive shares and express them in the observed
data server's coordinates. Query arithmetic can differ from tag arithmetic.
The operation is involutive, conditional on true keys, outputs and layout. -/
def ownFirst [Sub X] (s : Beaver.Side) (value first : X) : X :=
  match s with | .first => first | .second => value-first

private theorem own_twice [Lean.Grind.CommRing X] (s : Beaver.Side) (v a : X) :
    ownFirst s v (ownFirst s v a) = a := by cases s <;> simp [ownFirst] <;> grind only

def normalizeBase (s : Beaver.Side) (keys : KeyValues p) (b : RawEpoch.Base n m p k w) :
    RawEpoch.Base n m p k w where
  setup := {
    localKeys := (ownFirst s keys.db b.setup.localKeys.1,ownFirst s keys.stash b.setup.localKeys.2.1,
      ownFirst s keys.pad b.setup.localKeys.2.2)
    blocks := fun a => ownFirst s (shuffledBlock f.tables.2 f.pub.database a) (b.setup.blocks a)
    dbDummy := fun i => ownFirst s (f.pub.label (f.tables.1.1 (.inr i))) (b.setup.dbDummy i)
    stashDummy := fun i => ownFirst s (f.pub.label (f.tables.1.2 (.inr i))) (b.setup.stashDummy i) }
  slot i := {b.slot i with
    ownQuery := ownFirst s (f.pub.encode (f.trace i)) (b.slot i).ownQuery
    stashTag := ownFirst s (RawEpoch.wanted f i) (b.slot i).stashTag
    dbTag := ownFirst s (f.pub.label (f.tables.1.1 (.inl (f.trace i)))) (b.slot i).dbTag}

def baseIso (s : Beaver.Side) (keys : KeyValues p) : Iso (RawEpoch.Base n m p k w) (RawEpoch.Base n m p k w) where
  toFun := normalizeBase f s keys
  invFun := normalizeBase f s keys
  left_inv u := by simp only [normalizeBase, own_twice]
  right_inv u := by simp only [normalizeBase, own_twice]

/-- Key/input/output reconstruction for the actual online Gold call and
the setup call used for the independent padding key. -/
theorem data_gold_outputs (s : Beaver.Side) (key : KeyValues p) (t : RawEpoch.Tape T W n m k)
    (call : GoldCall m) :
    let g := (data T W f s key t).gold call
    ArithmeticWire.total g.outputs = match call with
      | .db i => f.pub.label (f.tables.1.1 (.inl (f.trace i)))
      | .stash i => RawEpoch.wanted f i
      | .pad i => f.pub.label (f.tables.1.2 (.inr i)) := by
  cases call <;> apply RawEpoch.sum_sharing


/-- The required functional specification at the Gold interface. Each
online argument is reconstructed in its actual sharing group before the
public encoding into the Gold domain. The preprocessing slot is public. -/
structure GoldFunction (m k p : Nat) where
  atIndex : Tag p → Word k → Tag p
  atSlot : Tag p → Fin m → Tag p

def valid (g : GoldFunction m k p) (j : GoldCall m) (f : GoldFrame m k p) : Prop :=
  let key := ArithmeticWire.total f.keys
  let out := ArithmeticWire.total f.outputs
  match j, f.inputs with
  | .db _, (.query x,.query y) | .stash _, (.query x,.query y) => out = g.atIndex key (x+y)
  | .pad i, (.publicSlot a,.publicSlot b) => a = i ∧ b = i ∧ out = g.atSlot key i
  | _, _ => False

structure GoldTables (pub : AppendixB.Public n k w p G) (db stash : Addr n m → G)
    (keys : KeyValues p) (g : GoldFunction m k p) : Prop where
  database : ∀ a, pub.label (db (.inl a)) = g.atIndex keys.db (pub.encode a)
  online : ∀ a, pub.label (stash (.inl a)) = g.atIndex keys.stash (pub.encode a)
  padding : ∀ i, pub.label (stash (.inr i)) = g.atSlot keys.pad i

private theorem add_sharing {X : Type} [Lean.Grind.CommRing X] (s : Beaver.Side) (x own : X) :
    (RawEpoch.sharing s x own).1 + (RawEpoch.sharing s x own).2 = x :=
  RawEpoch.sum_sharing s x own

theorem data_valid (s : Beaver.Side) (keys : KeyValues p) (g : GoldFunction m k p)
    (table : GoldTables f.pub f.tables.1.1 f.tables.1.2 keys g) (t : RawEpoch.Tape T W n m k)
    (j : GoldCall m) : valid g j ((data T W f s keys t).gold j) := by
  cases j <;> dsimp only [valid,data,Id.run,pure] <;>
    simp only [RawEpoch.sum_sharing,add_sharing,RawEpoch.wanted,table.database,table.online,table.padding,and_self]

def keySum (shares : KeyValues p × KeyValues p) : KeyValues p :=
  ⟨shares.1.db+shares.2.db,shares.1.stash+shares.2.stash,shares.1.pad+shares.2.pad⟩

omit [DecidableEq G] in
theorem dealer_valid (pub : AppendixB.Public n k w p G) (db stash : Addr n m → G)
    (layout : Layout n m) (q : Trace n m) (splits : DealerEpoch.Splits n m p w)
    (keys : KeyValues p × KeyValues p) (g : GoldFunction m k p)
    (table : GoldTables pub db stash (keySum keys) g) (t : AppendixB.DealerCoins T W m k)
    (j : GoldCall m) : valid g j ((dealer T W pub db stash layout q splits keys t).gold j) := by
  have cancel {X : Type} [Lean.Grind.CommRing X] (a b : X) : a + (b-a) = b := by grind only
  cases j <;> dsimp only [valid,dealer,Id.run,pure,freshFrame,ArithmeticWire.total] <;>
    simp only [cancel,table.database,table.online,table.padding,keySum,and_self]

end Shark.Frames
