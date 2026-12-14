import Shark.Iso
import Std

namespace Shark

/-- Real block addresses and the dummy address reserved for each request slot. -/
abbrev Addr (n m : Nat) := Sum (Fin n) (Fin m)

/-- No earlier request in this refresh period asked for the same block. -/
abbrev firstAccess (q : Fin m → Fin n) (i : Fin m) : Prop :=
  ∀ j : Fin m, j < i → q j ≠ q i

/-- Logical address opened by request `i`, before applying the secret shuffle. -/
def accessed (q : Fin m → Fin n) (i : Fin m) : Addr n m :=
  if firstAccess q i then .inl (q i) else .inr i

theorem accessed_of_first (q : Fin m → Fin n) (i : Fin m) (h : firstAccess q i) :
    accessed q i = .inl (q i) := ite_eq_left h

theorem accessed_of_repeat (q : Fin m → Fin n) (i : Fin m) (h : ¬ firstAccess q i) :
    accessed q i = .inr i := ite_eq_right h

private def firstIndex (q : Fin m → Fin n) (x : Fin n) : Option (Fin m) :=
  (List.finRange m).find? (fun i => q i == x)

private theorem firstIndex_spec (q : Fin m → Fin n) (x : Fin n) (i : Fin m) :
    firstIndex q x = some i ↔ q i = x ∧ firstAccess q i := by
  rw [firstIndex, List.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨hmatch, k, _, hslot, hearlier⟩
    have hki : k = i.val := by simpa using congrArg Fin.val hslot
    have hxi : q i = x := by simpa using hmatch
    refine ⟨hxi, fun j hj => ?_⟩
    have hjk : j.val < k := hki ▸ hj
    simpa [hxi] using hearlier j.val hjk
  · rintro ⟨rfl, hfirst⟩
    refine ⟨by simp, i.val, by simp, by simp, ?_⟩
    intro j hj
    let earlier : Fin m := ⟨j, Nat.lt_trans hj i.isLt⟩
    simpa [earlier] using hfirst earlier hj

/-- A stash containing the previously fetched logical addresses has the real
    address precisely when an earlier request asked for this block. -/
theorem accessed_real_before_iff (q : Fin m → Fin n) (i : Fin m) :
    (∃ j, j < i ∧ accessed q j = .inl (q i)) ↔ ∃ j, j < i ∧ q j = q i := by
  constructor
  · rintro ⟨j, hji, haddr⟩
    by_cases hfirst : firstAccess q j
    · rw [accessed_of_first q j hfirst] at haddr
      exact ⟨j, hji, Sum.inl.inj haddr⟩
    · rw [accessed_of_repeat q j hfirst] at haddr
      contradiction
  · rintro ⟨j, hji, hsame⟩
    cases h : firstIndex q (q i) with
    | none =>
      have absent := List.find?_eq_none.mp h j (List.mem_finRange j)
      simp [hsame] at absent
    | some k =>
      obtain ⟨hk, hfirst⟩ := (firstIndex_spec q (q i) k).mp h
      have hkj : k.val ≤ j.val := by
        apply Nat.le_of_not_gt
        intro hjk
        exact hfirst j hjk (hsame.trans hk.symm)
      exact ⟨k, Nat.lt_of_le_of_lt hkj hji,
        (accessed_of_first q k hfirst).trans (congrArg Sum.inl hk)⟩

/-- Exchange each first occurrence's slot with its real address. Repeated
    slots and real addresses absent from the trace are fixed points. -/
private def swapFirst (q : Fin m → Fin n) : Addr n m → Addr n m
  | .inl x => match firstIndex q x with
    | some i => .inr i
    | none => .inl x
  | .inr i => accessed q i

private theorem swapFirst_twice (q : Fin m → Fin n) (a : Addr n m) :
    swapFirst q (swapFirst q a) = a := by
  cases a with
  | inl x =>
    cases h : firstIndex q x with
    | none => simp [swapFirst, h]
    | some i =>
      obtain ⟨hxi, hfirst⟩ := (firstIndex_spec q x i).mp h
      simp only [swapFirst, h, accessed_of_first q i hfirst, hxi]
  | inr i =>
    by_cases hfirst : firstAccess q i
    · have h := (firstIndex_spec q (q i) i).mpr ⟨rfl, hfirst⟩
      simp only [swapFirst, accessed_of_first q i hfirst, h]
    · simp only [swapFirst, accessed_of_repeat q i hfirst]

/-- A permutation coupling the public slot trace to this request trace. -/
def slotPerm (q : Fin m → Fin n) : Iso (Addr n m) (Addr n m) where
  toFun := swapFirst q
  invFun := swapFirst q
  left_inv := swapFirst_twice q
  right_inv := swapFirst_twice q

@[simp] theorem slotPerm_dummy (q : Fin m → Fin n) (i : Fin m) :
    (slotPerm q).toFun (.inr i) = accessed q i := rfl

theorem accessed_injective (q : Fin m → Fin n) : Function.Injective (accessed q) := by
  intro i j h
  change (slotPerm q).toFun (.inr i) = (slotPerm q).toFun (.inr j) at h
  have hinv := congrArg (slotPerm q).invFun h
  simpa only [(slotPerm q).left_inv, Sum.inr.injEq] using hinv

end Shark
