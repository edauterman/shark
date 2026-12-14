import Shark.Frames
import Shark.PackedSecurity
import Shark.VectorDealer

namespace Shark.PackedFrames
open StashDPF (Word Tag Scheme)
open PrimitiveBoundary Channels

def packedWidth (w : Nat) : Nat → Nat | 0 => w | d+1 => w + packedWidth w d

/-- Serialize all words into one packet in a fixed public order. -/
def packWords (first : Word w) : {d : Nat} → (Fin d → Word w) → Word (packedWidth w d)
  | 0, _ => first
  | d+1, rest => first ++ packWords (d := d) (rest 0) (fun i => rest i.succ)

theorem packedWidth_eq (w d : Nat) : packedWidth w d = (d+1)*w := by
  induction d with
  | zero => simp [packedWidth]
  | succ d ih => simp only [packedWidth,ih,Nat.succ_mul]; omega

theorem packWords_injective {d : Nat} (a b : Word w) (x y : Fin d → Word w)
    (eq : packWords a x = packWords b y) : a = b ∧ x = y := by
  induction d generalizing a b with
  | zero => exact ⟨eq, funext (fun i => i.elim0)⟩
  | succ d ih =>
    have high := congrArg (fun z : Word (w + packedWidth w d) => z.extractLsb' (packedWidth w d) w) eq
    have low := congrArg (fun z : Word (w + packedWidth w d) => z.extractLsb' 0 (packedWidth w d)) eq
    simp only [packWords, BitVec.extractLsb'_append_eq_left] at high
    simp only [packWords, BitVec.extractLsb'_append_eq_right] at low
    obtain ⟨head,tail⟩ := ih _ _ _ _ low
    exact ⟨high, funext fun i => Fin.cases head (congrFun tail) i⟩

abbrev Pack (w d bw : Nat) := Word w → (Fin d → Word w) → Word bw

def packPlain (pack : Pack w d bw) (a : Plain k w) (extra : Fin d → Plain k w) : Plain k bw :=
  match a with
  | .query x => .query x
  | .reply x => .reply (pack x fun j => match extra j with | .query _ => 0 | .reply y => y)

def combineFrames (pack : Pack w d bw) (a : PrimitiveBoundary.Frames m k p w)
    (extra : Fin d → PrimitiveBoundary.Frames m k p w) : PrimitiveBoundary.Frames m k p bw :=
  ⟨a.gold, fun i pkt => packPlain pack (a.plaintext i pkt) (fun j => (extra j).plaintext i pkt)⟩

def visible (pack : Pack w d bw) (a : Option (Plain k w)) (extra : Fin d → Option (Plain k w)) :=
  a.bind fun x => if ∀ j, (extra j).isSome then
    some (packPlain pack x (fun j => (extra j).getD (.reply 0))) else none

def combinePorts (pack : Pack w d bw) (a : Ports m k p w H)
    (extra : Fin d → Fin m → Packet → Option (Plain k w)) : Ports m k p bw H :=
  ⟨a.gold,fun i pkt => ((a.packet i pkt).1,visible pack (a.packet i pkt).2 (fun j => extra j i pkt))⟩

theorem combine_consistent (role : ShareRole) (pack : Pack w d bw)
    (a : PrimitiveBoundary.Frames m k p w) (extra : Fin d → PrimitiveBoundary.Frames m k p w)
    (v : Ports m k p w H) (obs : Fin d → Fin m → Packet → Option (Plain k w))
    (base : Consistent role a v)
    (words : ∀ j i pkt y, obs j i pkt = some y → (extra j).plaintext i pkt = y) :
    Consistent role (combineFrames pack a extra) (combinePorts pack v obs) := by
  refine ⟨base.gold,?_⟩
  intro i pkt y h
  change visible pack (v.packet i pkt).2 (fun j => obs j i pkt) = some y at h
  cases e : (v.packet i pkt).2 with
  | none => simp [visible,e] at h
  | some x =>
    simp only [visible,e,Option.bind_some] at h
    split at h
    next all =>
      have eq j : (extra j).plaintext i pkt = (obs j i pkt).getD (.reply 0) := by
        cases wv : obs j i pkt with
        | none => have hj := all j; simp [wv] at hj
        | some b => exact words j i pkt b wv
      simp only [combineFrames,base.packet i pkt _ e,eq]
      exact Option.some.inj h
    next => contradiction

variable (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w))

def dataPorts (pack : Pack w d bw) (headers : Fin m → Packet → H)
    (v : PackedSecurity.DataView T W n m k d G) : Ports m k p bw H :=
  combinePorts pack (PrimitiveBoundary.dataPorts T W headers v.1) fun j i pkt =>
    packetPort ((v.2 j).2 i).reply.2 pkt

def dataWordTape (t : RawEpoch.Tape T W n m k) (r : VectorEpoch.RawTape n m w) :
    RawEpoch.Tape T W n m k :=
  ((VectorEpoch.early T W t r.1.1,fun i => ((t.1.2 i).1,r.1.2 i)),
   fun i => ((t.2 i).1,r.2 i))

def rawData [DecidableEq G] (pack : Pack w d bw) (f : RawEpoch.Fixed n m k p w G)
    (s : Beaver.Side) (words : Fin d → Fin n → Word w) (key : Frames.KeyValues p)
    (t : PackedSecurity.DataTape T W n m k d) :=
  combineFrames pack (Frames.data T W f s key t.1) (fun j =>
    Frames.data T W (VectorEpoch.fixed f (words j)) s key (dataWordTape T W t.1 (t.2 j)))

theorem data_consistent [DecidableEq G] (pack : Pack w d bw) (f : RawEpoch.Fixed n m k p w G)
    (s : Beaver.Side) (words : Fin d → Fin n → Word w) (key : Frames.KeyValues p)
    (t : PackedSecurity.DataTape T W n m k d) (headers : Fin m → Packet → H) :
    Consistent (Frames.asRole s) (rawData T W pack f s words key t)
      (dataPorts T W pack headers (VectorEpoch.raw T W f s words t)) := by
  apply combine_consistent
  · exact Frames.data_consistent T W f s key t.1 headers
  · intro j i pkt y
    exact (Frames.data_consistent T W (VectorEpoch.fixed f (words j)) s key
      (dataWordTape T W t.1 (t.2 j)) headers).packet i pkt y

abbrev DealerView (n m k d : Nat) (G D : Type) := AppendixB.DealerEpochView T W n m k G D ×
  (Fin d → Tags.Table n m (Word w × Word w) × (Fin m → RSSWire.View (Word w) ×
    StashDPF.WireView T W × ArithmeticWire.Triple (Word w) × Option (ShareClientView k w)))

def dealerPorts (pack : Pack w d bw) (headers : Fin m → Packet → H)
    (v : DealerView T W n m k d G D) : Ports m k p bw H :=
  combinePorts pack (PrimitiveBoundary.dealerPorts T W headers v.1) fun j i pkt =>
    (((v.2 j).2 i).2.2.2).map fun c => clientPlain c pkt

def rawDealer (pack : Pack w d bw) (pub : AppendixB.Public n k w p G)
    (dbLabels stashLabels : Addr n m → G) (layout : Layout n m) (q : Trace n m)
    (splits : DealerEpoch.Splits n m p w) (words : Fin d → Fin n → Word w)
    (keys : Frames.KeyValues p × Frames.KeyValues p)
    (t : AppendixB.DealerCoins T W m k × (Fin d → VectorDealer.Tape n m w)) :=
  combineFrames pack (Frames.dealer T W pub dbLabels stashLabels layout q splits keys t.1)
    (fun j => Frames.dealer T W {pub with database := words j} dbLabels stashLabels layout q
      {splits with dbBlocks := (t.2 j).1.1} keys (VectorDealer.projectCoins T W t.1 (t.2 j)))

theorem dealer_consistent (pack : Pack w d bw) (pub : AppendixB.Public n k w p G)
    (dbLabels stashLabels : Addr n m → G) (layout : Layout n m) (q : Trace n m)
    (splits : DealerEpoch.Splits n m p w) (words : Fin d → Fin n → Word w)
    (keys : Frames.KeyValues p × Frames.KeyValues p) (dbKey : D) (C : Fin m → Bool)
    (t : AppendixB.DealerCoins T W m k × (Fin d → VectorDealer.Tape n m w)) (headers : Fin m → Packet → H) :
    Consistent .shuffler (rawDealer T W pack pub dbLabels stashLabels layout q splits words keys t)
      (dealerPorts T W pack headers (VectorDealer.raw T W pub dbLabels stashLabels layout q splits dbKey C words t)) := by
  apply combine_consistent
  · exact Frames.dealer_consistent T W pub dbLabels stashLabels layout q splits dbKey C keys t.1 headers
  · intro j i pkt y
    exact (Frames.dealer_consistent T W {pub with database := words j} dbLabels stashLabels layout q
      {splits with dbBlocks := (t.2 j).1.1} dbKey C keys (VectorDealer.projectCoins T W t.1 (t.2 j)) headers).packet i pkt y


def owner (pkt : Packet) : Beaver.Side := match pkt with | .query s | .reply s => s

def allowed (s : Beaver.Side) (colludes : Bool) (pkt : Packet) : Bool :=
  colludes || (match s, owner pkt with | .first,.first | .second,.second => true | _,_ => false)

private theorem data_available (s : Beaver.Side) (colludes : Bool) (idx query : Word k)
    (f stash db : Word w × Word w) (mask : Word w) (t : ArithmeticWire.Triple (Word w))
    (pkt : Packet) :
    (packetPort (ArithmeticWire.wordReal s colludes idx query f stash db mask t).2 pkt).isSome =
      allowed s colludes pkt := by
  cases s <;> cases colludes <;> cases pkt with
  | query j => cases j <;> rfl
  | reply j => cases j <;> rfl

private theorem visible_available (pack : Pack w d bw) (a : Option (Plain k w))
    (extra : Fin d → Option (Plain k w)) (h : ∀ j, (extra j).isSome = a.isSome) :
    (visible pack a extra).isSome = a.isSome := by
  cases a with
  | none => rfl
  | some x =>
    have ok : ∀ j, (extra j).isSome = true := h
    simp [visible,ok]

/-- Every word in every authorized plaintext is present at the same channel
endpoint. In particular packing preserves a colluding client's two replies. -/
theorem data_visible [DecidableEq G] (pack : Pack w d bw) (f : RawEpoch.Fixed n m k p w G)
    (s : Beaver.Side) (words : Fin d → Fin n → Word w)
    (t : PackedSecurity.DataTape T W n m k d) (headers : Fin m → Packet → H)
    (i : Fin m) (pkt : Packet) :
    (((dataPorts T W pack headers (VectorEpoch.raw T W f s words t)).packet i pkt).2).isSome =
      allowed s (f.corrupt i) pkt := by
  let base := (PrimitiveBoundary.dataPorts T W headers (RawEpoch.raw f T W s t.1)).packet i pkt
  let extra := fun j => packetPort ((VectorEpoch.rawWord T W f (words j) s t.1 (t.2 j)).2 i).reply.2 pkt
  have h0 : base.2.isSome = allowed s (f.corrupt i) pkt := data_available s _ _ _ _ _ _ _ _ pkt
  have all j : (extra j).isSome = allowed s (f.corrupt i) pkt := data_available s _ _ _ _ _ _ _ _ pkt
  exact (visible_available pack base.2 extra (fun j => (all j).trans h0.symm)).trans h0

theorem dealer_visible (pack : Pack w d bw) (pub : AppendixB.Public n k w p G)
    (dbLabels stashLabels : Addr n m → G) (layout : Layout n m) (q : Trace n m)
    (splits : DealerEpoch.Splits n m p w) (words : Fin d → Fin n → Word w)
    (dbKey : D) (C : Fin m → Bool) (t : AppendixB.DealerCoins T W m k × (Fin d → VectorDealer.Tape n m w))
    (headers : Fin m → Packet → H) (i : Fin m) (pkt : Packet) :
    (((dealerPorts T W pack headers (VectorDealer.raw T W pub dbLabels stashLabels layout q splits dbKey C words t)).packet i pkt).2).isSome =
      C i := by
  cases hc : C i <;>
    simp [dealerPorts,combinePorts,PrimitiveBoundary.dealerPorts,VectorDealer.raw,VectorDealer.rawWord,
      DealerEpoch.run,ArithmeticWire.dealerReal,hc,visible]

end Shark.PackedFrames
