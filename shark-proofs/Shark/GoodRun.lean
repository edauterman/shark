import Shark.EndToEnd

/-! The protocol model's run on every key.

    `rawCore` branches on a label collision: on colliding keys it returns
    whatever view the trial's failure handler supplies. Here the handler is
    fixed to the same formula the model uses on collision-free keys, with the
    primitive frames that formula determines. A trial built this way has no
    free collision behaviour, its frames are consistent with its view, and
    the cost of its collision branch is the cost of the ordinary run. -/
namespace Shark.EndToEnd
open SecurityTheorem (Role)
open PrimitiveBoundary (Consistent)

variable (x : Parameters)

/-- The model's run in the role's coordinates, with the incident seeds'
    masks written onto the tape. No branch on the keys. -/
def goodCore : (r : Role) → SplitInput x r → Trace x.n x.m → (Fin x.m → Bool) →
    Key x r → Raw x r → View x r
  | .data s, _, q, C => fun kt t =>
    VectorEpoch.raw x.tagDPF x.wordDPF ⟨x.store, TagSetup.dataKeys x.db x.stash x.pad kt, q, C⟩
      s x.words t
  | .dealer, splits, q, C => fun kt t =>
    VectorDealer.raw x.tagDPF x.wordDPF x.store (x.db kt.1.1) (Tags.keyedTable x.stash x.pad kt.2)
      kt.1.2 q (splits kt) kt.1.1 C x.words t

/-- The primitive frames of that run. -/
def goodFrames : (r : Role) → SplitInput x r → (Key x r → KeyShares x r) → Trace x.n x.m →
    (Fin x.m → Bool) → Key x r → Raw x r → PrimitiveBoundary.Frames x.m x.k x.p (Width x)
  | .data s, _, shares, q, C => fun kt t =>
    PackedFrames.rawData x.tagDPF x.wordDPF (pack x)
      ⟨x.store, TagSetup.dataKeys x.db x.stash x.pad kt, q, C⟩ s x.words (shares kt) t
  | .dealer, splits, shares, q, _ => fun kt t =>
    PackedFrames.rawDealer x.tagDPF x.wordDPF (pack x) x.store (x.db kt.1.1)
      (Tags.keyedTable x.stash x.pad kt.2) kt.1.2 q (splits kt) x.words (shares kt) t

/-- The failure handler that keeps running the protocol model. -/
def keepRunning (r : Role) (splits : SplitInput x r) (shares : Key x r → KeyShares x r)
    (q : Trace x.n x.m) (C : Fin x.m → Bool) (k : Key x r) (t : Raw x r) :
    ConcreteSecurity.Failure x.m x.k x.p (Width x) (View x r) :=
  ⟨goodCore x r splits q C k t, goodFrames x r splits shares q C k t⟩

theorem keepRunning_consistent (r : Role) (splits : SplitInput x r)
    (shares : Key x r → KeyShares x r) (q : Trace x.n x.m) (C : Fin x.m → Bool)
    (k : Key x r) (t : Raw x r) :
    Consistent (shareRole r) (keepRunning x r splits shares q C k t).frames
      (ports x r (keepRunning x r splits shares q C k t).view) := by
  cases r with
  | data s =>
    exact PackedFrames.data_consistent x.tagDPF x.wordDPF (pack x) _ s x.words _ t x.headers
  | dealer =>
    exact PackedFrames.dealer_consistent x.tagDPF x.wordDPF (pack x) x.store _ _ _ q _
      x.words _ k.1.1 C t x.headers

/-- The incident seeds' masks, written onto a raw tape. -/
def pinned : (r : Role) → Raw x r → Raw x r
  | .data s => fun t => (PackedSeeds.rawDataCoordinates x.tagDPF x.wordDPF x.d s).put t
      (PackedSeeds.dataMasks s x.expand x.known)
  | .dealer => fun t => (PackedSeeds.dealerCoordinates x.tagDPF x.wordDPF x.d).put t
      (PackedSeeds.dealerMasks x.expand x.known)

/-- A trial whose collision branch is the model's ordinary run. -/
structure KeepsRunning (r : Role) (e : Instantiation x r) (t : Trial x r) : Prop where
  failure : t.failure = keepRunning x r e.splits e.keyShares t.query t.corrupt

variable {x}

/-- With that handler the modeled run is one formula on all keys. -/
theorem rawCore_keepRunning {r : Role} {e : Instantiation x r} {t : Trial x r}
    (h : KeepsRunning x r e t) (k : Key x r) (u : Raw x r) :
    rawCore x r e t k u = goodCore x r e.splits t.query t.corrupt k (pinned x r u) := by
  cases r with
  | data s =>
    simp only [rawCore, PackedSeedBound.dataRaw, PackedSecurity.dataRun, h.failure, keepRunning,
      goodCore, pinned, ite_self]
  | dealer =>
    simp only [rawCore, PackedSeedBound.dealerRaw, PackedSecurity.dealerRun, h.failure, keepRunning,
      goodCore, pinned, ite_self]

/-- On collision-free keys every trial's modeled run is that formula. -/
theorem rawCore_good {r : Role} (e : Instantiation x r) (t : Trial x r) (k : Key x r)
    (u : Raw x r) (good : keyBad x r k = false) :
    rawCore x r e t k u = goodCore x r e.splits t.query t.corrupt k (pinned x r u) := by
  cases r with
  | data s =>
    change BlockStore.dataBad x.db x.stash x.pad k = false at good
    simp only [rawCore, PackedSeedBound.dataRaw, PackedSecurity.dataRun, good, goodCore, pinned,
      Bool.false_eq_true, ↓reduceIte]
  | dealer =>
    change BlockStore.dealerBad x.db x.stash x.pad k = false at good
    simp only [rawCore, PackedSeedBound.dealerRaw, PackedSecurity.dealerRun, good, goodCore, pinned,
      Bool.false_eq_true, ↓reduceIte]

theorem KeepsRunning.bad {r : Role} {e : Instantiation x r} {t : Trial x r}
    (h : KeepsRunning x r e t) (k : Key x r) (a : Raw x r) :
    Consistent (shareRole r) (t.failure k a).frames (ports x r (t.failure k a).view) := by
  rw [h.failure]
  exact keepRunning_consistent x r _ _ _ _ k a

end Shark.EndToEnd
