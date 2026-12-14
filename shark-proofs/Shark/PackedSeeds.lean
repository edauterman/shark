import Shark.VectorEpoch
import Shark.ConcreteSecurity
import Shark.VectorDealer

/-! The packed row and response wires reuse shared edge seeds. The seed expansion
    supplies **all** its words and slots jointly. For each fixed pair of disclosed
    incident seeds the raw packed and normalized packed experiments agree. -/
namespace Shark.PackedSeeds
open StashDPF (Tag Word Scheme)
open Channels (Edge Known)
open ChannelsRaw (Coordinates)

/-- Every coordinate is indexed by its purpose, word, slot and edge in the
    actual expander. This interface allows arbitrary correlation across outputs,
    including between the scalar expansion and the extra words. -/
structure Expand (d m p w : Nat) (Seed : Type) where
  scalar : Channels.Expand m p w Seed
  extra : Edge → Seed → Fin d → Fin m → Word w × Word w -- row and reply

def prod (L : Coordinates A B) (M : Coordinates C D) : Coordinates (A × C) (B × D) where
  get a := (L.get a.1, M.get a.2)
  put a x := (L.put a.1 x.1, M.put a.2 x.2)
  read_write _ _ := Prod.ext (L.read_write ..) (M.read_write ..)
  write_read _ := Prod.ext (L.write_read ..) (M.write_read ..)
  overwrite _ _ _ := Prod.ext (L.overwrite ..) (M.overwrite ..)

def pi {i : Type} {A B : i → Type} (Ls : (j : i) → Coordinates (A j) (B j)) :
    Coordinates ((j : i) → A j) ((j : i) → B j) where
  get a j := (Ls j).get (a j)
  put a x j := (Ls j).put (a j) (x j)
  read_write _ _ := funext (fun j => (Ls j).read_write ..)
  write_read _ := funext (fun j => (Ls j).write_read ..)
  overwrite _ _ _ := funext (fun j => (Ls j).overwrite ..)

private def incident (s : Beaver.Side) (e : RSSWire.Edges R) : R × R :=
  match s with | .first => (e.e01,e.e12) | .second => (e.e12,e.e20)

private def setIncident (s : Beaver.Side) (e : RSSWire.Edges R) (r : R × R) :=
  match s with
  | .first => {e with e01 := r.1, e12 := r.2}
  | .second => {e with e12 := r.1, e20 := r.2}

abbrev DataExtra (m w : Nat) := Fin m → (Word w × Word w) × Word w

def rawWordCoordinates (s : Beaver.Side) :
    Coordinates (VectorEpoch.RawTape n m w) (DataExtra m w) where
  get t i := (incident s (t.1.1.2 i), t.1.1.1.2 i)
  put t x := ((((t.1.1.1.1,fun i => (x i).2),fun i => setIncident s (t.1.1.2 i) (x i).1),t.1.2),t.2)
  read_write := by cases s <;> intros <;> rfl
  write_read := by cases s <;> intros <;> rfl
  overwrite := by cases s <;> intros <;> rfl

def simWordCoordinates :
    Coordinates (VectorEpoch.SimTape n m w) (DataExtra m w) where
  get t i := (((t.1.1.2 i).prev,(t.1.1.2 i).next), t.1.1.1.2 i)
  put t x := ((((t.1.1.1.1,fun i => (x i).2),fun i => {t.1.1.2 i with
    prev := (x i).1.1, next := (x i).1.2}),t.1.2),t.2)
  read_write := by intros; rfl
  write_read := by intros; rfl
  overwrite := by intros; rfl

def dataExtraMasks (s : Beaver.Side) (z : Expand d m p w Seed) (seeds : Known Seed)
    (j : Fin d) (i : Fin m) : (Word w × Word w) × Word w :=
  let prev := z.extra (match s with | .first => .dealerOne | .second => .oneTwo) seeds.prev j i
  let next := z.extra (match s with | .first => .oneTwo | .second => .twoDealer) seeds.next j i
  ((prev.1, next.1), match s with | .first => next.2 | .second => prev.2)

variable {n m k : Nat}
variable (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w))

def rawDataCoordinates (d : Nat) (s : Beaver.Side) := prod (ChannelsRaw.rawCoordinates (n := n) (m := m) (k := k) T W s)
  (pi fun _ : Fin d => rawWordCoordinates (n := n) (m := m) (w := w) s)

def simDataCoordinates (d : Nat) := prod (ChannelsRaw.dataCoordinates (n := n) (m := m) (k := k) T W)
  (pi fun _ : Fin d => simWordCoordinates (n := n) (m := m) (w := w))

def dataMasks (s : Beaver.Side) (z : Expand d m p w Seed) (seeds : Known Seed) :=
  (ChannelsRaw.dataMasks s z.scalar seeds, dataExtraMasks s z seeds)

variable [DecidableEq G] (f : RawEpoch.Fixed n m k p w G)

theorem word_preserves (db : Fin n → Word w) (s : Beaver.Side)
    (t : RawEpoch.Tape T W n m k) (u : VectorEpoch.RawTape n m w) :
    simWordCoordinates.get ((VectorEpoch.iso T W f db s t).toFun u) = (rawWordCoordinates s).get u := by
  cases s <;> rfl

/-- One triangular change of all raw tapes, restricted to the actual shared
    incident streams. Each data server retains both row edge words and the
    common data-server reply-mask word at every slot and every coordinate. -/
theorem data_normalizes (di : Function.Injective f.tables.1.1) (si : Function.Injective f.tables.1.2)
    (s : Beaver.Side) (words : Fin d → Fin n → Word w) (z : Expand d m p w Seed)
    (seeds : Known Seed) :
    UniformEquivalent
      (fun t => VectorEpoch.raw T W f s words ((rawDataCoordinates T W d s).put t (dataMasks s z seeds)))
      (fun t =>
        let u := (simDataCoordinates T W d).put t (dataMasks s z seeds)
        VectorEpoch.extend T W s f.pub words (disclose f.corrupt f.trace) u.2 (RawEpoch.normalized f T W s u.1)) := by
  let e := RawEpoch.fiber (RawEpoch.dataIso f T W di si s)
    (fun t => Iso.pi fun j => VectorEpoch.iso T W f (words j) s t)
  refine ChannelsRaw.pinned (rawDataCoordinates T W d s) (simDataCoordinates T W d) e ?_
    (dataMasks s z seeds) (VectorEpoch.raw T W f s words) (fun u => VectorEpoch.extend T W s f.pub
      words (disclose f.corrupt f.trace) u.2 (RawEpoch.normalized f T W s u.1)) ?_
  · intro t
    exact Prod.ext (ChannelsRaw.data_preserves T W f di si s t.1)
      (funext fun j => word_preserves T W f (words j) s t.1 (t.2 j))
  · intro t
    dsimp only [e,RawEpoch.fiber,Iso.pi,VectorEpoch.extend,VectorEpoch.raw]
    rw [RawEpoch.data_agrees f T W di si s]
    exact congrArg (_ , ·) (funext fun j => VectorEpoch.word_agrees T W f (words j) di si s t.1 (t.2 j))

private def hiddenWord (s : Beaver.Side) (e : RSSWire.Edges R) :=
  match s with | .first => e.e20 | .second => e.e01

private def setHiddenWord (s : Beaver.Side) (e : RSSWire.Edges R) (r : R) :=
  match s with | .first => {e with e20 := r} | .second => {e with e01 := r}

def hiddenDataWord (s : Beaver.Side) : Coordinates (VectorEpoch.RawTape n m w) (Fin m → Word w) where
  get t i := hiddenWord s (t.1.1.2 i)
  put t x := (((t.1.1.1,fun i => setHiddenWord s (t.1.1.2 i) (x i)),t.1.2),t.2)
  read_write := by cases s <;> intros <;> rfl
  write_read := by cases s <;> intros <;> rfl
  overwrite := by cases s <;> intros <;> rfl

abbrev DataStream (d m p w : Nat) := ConcreteSecurity.DataStream m p w × (Fin d → Fin m → Word w)
def oppositeData (d : Nat) (s : Beaver.Side) :
    Coordinates (RawEpoch.Tape T W n m k × (Fin d → VectorEpoch.RawTape n m w)) (DataStream d m p w) :=
  prod (ConcreteSecurity.oppositeData T W s) (pi fun _ => hiddenDataWord s)

def dataExpansion (s : Beaver.Side) (z : Expand d m p w Seed) (seed : Seed) : DataStream d m p w :=
  (ConcreteSecurity.dataExpansion s z.scalar seed,fun j i =>
    (z.extra (match s with | .first => .twoDealer | .second => .dealerOne) seed j i).1)

theorem data_disjoint (s : Beaver.Side) (z : Expand d m p w Seed) (seeds : Known Seed)
    (t : RawEpoch.Tape T W n m k × (Fin d → VectorEpoch.RawTape n m w)) (stream : DataStream d m p w) :
    (oppositeData T W d s).put ((rawDataCoordinates T W d s).put t (dataMasks s z seeds)) stream =
      (rawDataCoordinates T W d s).put ((oppositeData T W d s).put t stream) (dataMasks s z seeds) := by
  cases s <;> rfl

abbrev DealerExtra (m w : Nat) := Fin m → Word w × Word w

def dealerWordCoordinates : Coordinates (VectorDealer.Tape n m w) (DealerExtra m w) where
  get t i := ((t.1.2 i).row.prev, (t.1.2 i).row.next)
  put t x := ((t.1.1,fun i => {t.1.2 i with row := {(t.1.2 i).row with
    prev := (x i).1, next := (x i).2}}),t.2)
  read_write := by intros; rfl
  write_read := by intros; rfl
  overwrite := by intros; rfl

def dealerCoordinates (d : Nat) := prod (ChannelsRaw.dealerCoordinates (m := m) (k := k) T W)
  (pi fun _ : Fin d => dealerWordCoordinates (n := n) (m := m) (w := w))

def dealerMasks (z : Expand d m p w Seed) (seeds : Known Seed) :=
  (ChannelsRaw.dealerMasks z.scalar seeds,fun j i =>
    ((z.extra .twoDealer seeds.prev j i).1,(z.extra .dealerOne seeds.next j i).1))

def hiddenDealerWord : Coordinates (VectorDealer.Tape n m w) (DealerExtra m w) where
  get t i := ((t.1.2 i).row.incoming, t.2 i)
  put t x := ((t.1.1,fun i => {t.1.2 i with row := {(t.1.2 i).row with
    incoming := (x i).1}}),fun i => (x i).2)
  read_write := by intros; rfl
  write_read := by intros; rfl
  overwrite := by intros; rfl

abbrev DealerStream (d m p w : Nat) := ConcreteSecurity.DealerStream m p w × (Fin d → DealerExtra m w)

def oppositeDealer (d : Nat) : Coordinates
    (AppendixB.DealerCoins T W m k × (Fin d → VectorDealer.Tape n m w)) (DealerStream d m p w) :=
  prod (ConcreteSecurity.oppositeDealer T W) (pi fun _ => hiddenDealerWord)

def dealerExpansion (z : Expand d m p w Seed) (seed : Seed) : DealerStream d m p w :=
  (ConcreteSecurity.dealerExpansion z.scalar seed, z.extra .oneTwo seed)

theorem dealer_disjoint (z : Expand d m p w Seed) (seeds : Known Seed)
    (t : AppendixB.DealerCoins T W m k × (Fin d → VectorDealer.Tape n m w))
    (stream : DealerStream d m p w) :
    (oppositeDealer T W d).put ((dealerCoordinates T W d).put t (dealerMasks z seeds)) stream =
      (dealerCoordinates T W d).put ((oppositeDealer T W d).put t stream) (dealerMasks z seeds) := by rfl

omit [DecidableEq G] in
theorem dealer_normalizes (pub : AppendixB.Public n k w p G) (db labels : Tags.Table n m G)
    (layout : Layout n m) (q : Trace n m) (splits : DealerEpoch.Splits n m p w)
    (key : D) (C : Fin m → Bool) (good : Function.Injective labels)
    (words : Fin d → Fin n → Word w) (z : Expand d m p w Seed) (seeds : Known Seed) :
    UniformEquivalent
      (fun t => VectorDealer.raw T W pub db labels layout q splits key C words
        ((dealerCoordinates T W d).put t (dealerMasks z seeds)))
      (fun t =>
        let u := (dealerCoordinates T W d).put t (dealerMasks z seeds)
        VectorDealer.extend T W pub words (disclose C q) u.2
          (DealerEpoch.normalized T W pub db labels layout q key C u.1)) := by
  let e := RawEpoch.fiber (DealerEpoch.coupling T W pub labels layout q splits)
    (fun t => Iso.pi fun j => VectorDealer.iso T W pub labels layout q splits (words j) t)
  refine ChannelsRaw.pinned (dealerCoordinates T W d) (dealerCoordinates T W d) e ?_
    (dealerMasks z seeds) (VectorDealer.raw T W pub db labels layout q splits key C words)
    (fun t => VectorDealer.extend T W pub words (disclose C q) t.2
      (DealerEpoch.normalized T W pub db labels layout q key C t.1)) ?_
  · intro t
    exact Prod.ext (ChannelsRaw.dealer_preserves T W pub labels layout q splits t.1) rfl
  · intro t
    dsimp only [e,RawEpoch.fiber,Iso.pi,VectorDealer.extend,VectorDealer.raw]
    rw [DealerEpoch.raw_dealer_agrees T W pub db labels layout q splits key C good]
    exact congrArg (_ , ·) (funext fun j =>
      VectorDealer.word_agrees T W pub db labels layout q splits key C good (words j) t.1 (t.2 j))

end Shark.PackedSeeds
