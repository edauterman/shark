import Shark.Access

namespace Shark

private def priorSlots (i : Fin m) : List (Fin m) :=
  (List.finRange m).filter (fun j => decide (j < i))

@[simp] private theorem mem_priorSlots (j i : Fin m) : j ∈ priorSlots i ↔ j < i := by
  simp [priorSlots]

/-- Look up the row of the stash with the requested tag. Row j was appended
after reading the address in history j; only earlier rows are present. -/
def lookupStash (tag : Iso (Addr n m) (Addr n m)) (history : Fin m → Addr n m)
    (target : Fin n) (i : Fin m) : Option (Fin m) :=
  (priorSlots i).find? (fun j => decide (tag.toFun (history j) = tag.toFun (.inl target)))

private theorem lookup_none_iff_first (tag : Iso (Addr n m) (Addr n m))
    (q : Fin m → Fin n) (i : Fin m) :
    lookupStash tag (accessed q) (q i) i = none ↔ firstAccess q i := by
  rw [lookupStash, List.find?_eq_none]
  constructor
  · intro absent j hj same
    obtain ⟨k, hk, ha⟩ := (accessed_real_before_iff q i).mpr ⟨j, hj, same⟩
    exact absent k ((mem_priorSlots k i).mpr hk) (by simp [ha])
  · intro first j hj eq
    have tagEq : tag.toFun (accessed q j) = tag.toFun (.inl (q i)) := by simpa using eq
    have addrEq : accessed q j = .inl (q i) := by
      simpa only [tag.left_inv] using congrArg tag.invFun tagEq
    obtain ⟨k, hk, same⟩ := (accessed_real_before_iff q i).mp
      ⟨j, (mem_priorSlots j i).mp hj, addrEq⟩
    exact first k hk same

/-- Choose the real address on a stash miss and the slot's dummy on a hit. -/
def selectAddress (tag : Iso (Addr n m) (Addr n m)) (history : Fin m → Addr n m)
    (q : Fin m → Fin n) (i : Fin m) : Addr n m :=
  match lookupStash tag history (q i) i with
  | none => .inl (q i)
  | some _ => .inr i

def readAddress (tag : Iso (Addr n m) (Addr n m)) (q : Fin m → Fin n)
    (i : Fin m) : Addr n m := selectAddress tag (accessed q) q i

theorem readAddress_eq_accessed (tag : Iso (Addr n m) (Addr n m))
    (q : Fin m → Fin n) (i : Fin m) : readAddress tag q i = accessed q i := by
  unfold readAddress selectAddress
  cases h : lookupStash tag (accessed q) (q i) i with
  | none => exact (accessed_of_first q i ((lookup_none_iff_first tag q i).mp h)).symm
  | some j =>
    apply (accessed_of_repeat q i _).symm
    intro first
    rw [(lookup_none_iff_first tag q i).mpr first] at h
    contradiction

private theorem lookupStash_congr (tag : Iso (Addr n m) (Addr n m))
    (r s : Fin m → Addr n m) (target : Fin n) (i : Fin m)
    (prior : ∀ j, j < i → r j = s j) :
    lookupStash tag r target i = lookupStash tag s target i := by
  let test (history : Fin m → Addr n m) (j : Fin m) :=
    decide (tag.toFun (history j) = tag.toFun (.inl target))
  have same (rows : List (Fin m)) (h : ∀ j ∈ rows, r j = s j) :
      rows.find? (test r) = rows.find? (test s) := by
    induction rows with
    | nil => rfl
    | cons j js ih =>
      have head : test r j = test s j := by simp only [test, h j (by simp)]
      have tail := ih (fun k hk => h k (List.mem_cons_of_mem j hk))
      simp only [List.find?_cons, head, tail]
  exact same (priorSlots i) fun j hj => prior j ((mem_priorSlots j i).mp hj)

/-- The sequential state transition uniquely determines the ideal address
trace: at each step, its lookup depends only on the rows actually appended
in previous steps. -/
theorem history_eq_accessed (tag : Iso (Addr n m) (Addr n m)) (q : Fin m → Fin n)
    (history : Fin m → Addr n m)
    (step : ∀ i, history i = selectAddress tag history q i) :
    history = accessed q := by
  funext i
  induction i using (measure (fun j : Fin m => j.val)).wf.induction with
  | h i ih =>
    rw [step i, ← readAddress_eq_accessed tag q i]
    unfold readAddress selectAddress
    rw [lookupStash_congr tag history (accessed q) (q i) i (fun j hj => ih j hj)]

/-- Database indexed by physical position. Unshuffling recovers either a real
block or the zero stored at a reserved dummy address. -/
def shuffledBlock (shuffle : Iso (Addr n m) (Addr n m)) (db : Fin n → BitVec b)
    (position : Addr n m) : BitVec b :=
  match shuffle.invFun position with
  | .inl x => db x
  | .inr _ => 0

/-- The tag and payload appended after a read, including dummy reads. -/
def stashRow (tag shuffle : Iso (Addr n m) (Addr n m)) (db : Fin n → BitVec b)
    (history : Fin m → Addr n m) (j : Fin m) : Addr n m × BitVec b :=
  (tag.toFun (history j), shuffledBlock shuffle db (shuffle.toFun (history j)))

/-- Serve a hit from the matching prior row and a miss from the shuffled DB.
In either case the protocol issues the physical read at shuffle(readAddress). -/
def readResult (tag shuffle : Iso (Addr n m) (Addr n m)) (db : Fin n → BitVec b)
    (q : Fin m → Fin n) (i : Fin m) : BitVec b :=
  let fetched := shuffledBlock shuffle db (shuffle.toFun (readAddress tag q i))
  match lookupStash tag (accessed q) (q i) i with
  | some j => (stashRow tag shuffle db (accessed q) j).2
  | none => fetched

theorem readResult_eq (tag shuffle : Iso (Addr n m) (Addr n m)) (db : Fin n → BitVec b)
    (q : Fin m → Fin n) (i : Fin m) : readResult tag shuffle db q i = db (q i) := by
  unfold readResult
  cases h : lookupStash tag (accessed q) (q i) i with
  | none => simp [readAddress, selectAddress, h, shuffledBlock, shuffle.left_inv]
  | some j =>
    have tagEq : tag.toFun (accessed q j) = tag.toFun (.inl (q i)) := by
      simpa using List.find?_some (p := fun j => decide (tag.toFun (accessed q j) =
        tag.toFun (.inl (q i)))) h
    have addrEq : accessed q j = .inl (q i) := by
      simpa only [tag.left_inv] using congrArg tag.invFun tagEq
    simp [stashRow, shuffledBlock, shuffle.left_inv, addrEq]

end Shark
