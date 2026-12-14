import Shark.BitTransfer

/-! A polynomial-length list of all the readable bits, with no extraneous
    predicates. The list may repeat a bit. These closure rules also apply
    to bounded prefixes of lists and to finite tables. -/
namespace Shark.Protocol
open Circuits Nand

def Small (L : Nat → BitLayout) (A : Nat → Type) [∀ l, Shape (A l)] : Prop :=
  ∃ ps : ∀ l, List (A l → Bool), Polynomial (fun l => (ps l).length) ∧
    ∀ l p, p ∈ ps l ↔ Shape.reads (L l) p

namespace Small
variable {L : Nat → BitLayout} {A B : Nat → Type} [∀ l, Shape (A l)] [∀ l, Shape (B l)]
    {n m : Nat → Nat}

omit [∀ l, Shape (B l)] in
theorem via (f : ∀ l, B l → A l) (ha : Small L A) :
    @Small L B (fun l => Shape.via (f l)) := by
  obtain ⟨ps,poly,mem⟩ := ha
  refine ⟨fun l => (ps l).map (fun g x => g (f l x)), by simpa using poly, ?_⟩
  intro l p
  simp only [List.mem_map, mem, Shape.reads]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm


theorem prod (ha : Small L A) (hb : Small L B) : Small L (fun l => A l × B l) := by
  obtain ⟨ps,p₁,mem₁⟩ := ha
  obtain ⟨qs,p₂,mem₂⟩ := hb
  refine ⟨fun l => (ps l).map (fun g x => g x.1) ++ (qs l).map (fun g x => g x.2),
    by simpa using p₁.add p₂, ?_⟩
  intro l p
  rw [List.mem_append]
  simp only [List.mem_map, mem₁, mem₂, Shape.reads]
  exact or_congr (exists_congr fun _ => and_congr_right fun _ => eq_comm)
    (exists_congr fun _ => and_congr_right fun _ => eq_comm)

theorem sum (ha : Small L A) (hb : Small L B) : Small L (fun l => A l ⊕ B l) := by
  obtain ⟨ps,p₁,mem₁⟩ := ha
  obtain ⟨qs,p₂,mem₂⟩ := hb
  refine ⟨fun l => (Sum.elim (fun _ => false) (fun _ => true)) ::
    ((ps l).map (fun g => Sum.elim g (fun _ => false)) ++
     (qs l).map (fun g => Sum.elim (fun _ => false) g)),
    by simpa using (p₁.add p₂).add (Polynomial.const 1), ?_⟩
  intro l p
  simp only [List.mem_cons, List.mem_append, List.mem_map, mem₁, mem₂, Shape.reads]
  exact or_congr Iff.rfl (or_congr (exists_congr fun _ => and_congr_right fun _ => eq_comm)
    (exists_congr fun _ => and_congr_right fun _ => eq_comm))

theorem option (ha : Small L A) : Small L (fun l => Option (A l)) := by
  obtain ⟨ps,poly,mem⟩ := ha
  let bit (l : Nat) : List (Option (A l) → Bool) :=
    if Shape.presence (A := A l) (L l) then [Option.isSome] else []
  have hbit : Polynomial (fun l => (bit l).length) :=
    polynomial_le (Polynomial.const 1) fun l => by unfold bit; split <;> simp
  refine ⟨fun l => bit l ++ (ps l).map (fun g x => x.elim false g),
    by simpa using hbit.add poly, ?_⟩
  intro l p
  simp only [List.mem_append, List.mem_map, mem, Shape.reads]
  refine or_congr ?_ (exists_congr fun _ => and_congr_right fun _ => eq_comm)
  unfold bit
  split <;> simp_all

private theorem length_cross {X Y Z : Type} (xs : List X) (ys : List Y) (f : X → Y → Z) :
    (xs.flatMap fun x => ys.map (f x)).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]

private theorem fn {I : Nat → Type} (ha : Small L A) (xs : ∀ l, List (I l))
    (poly : Polynomial (fun l => (xs l).length)) (all : ∀ l i, i ∈ xs l) :
    Small L (fun l => I l → A l) := by
  obtain ⟨ps,poly',mem⟩ := ha
  refine ⟨fun l => (xs l).flatMap (fun i => (ps l).map (fun g x => g (x i))), ?_, ?_⟩
  · simpa only [length_cross] using poly.mul poly'
  intro l p
  simp only [List.mem_flatMap, List.mem_map, mem, all, true_and, Shape.reads]
  exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => eq_comm

theorem list (ha : Small L A) (poly : Polynomial (fun l => (L l).maxList)) :
    Small L (fun l => List (A l)) := by
  obtain ⟨ps,poly',mem⟩ := ha.option
  refine ⟨fun l => (List.finRange (L l).maxList).flatMap
    (fun i => (ps l).map (fun g xs => g xs[i.val]?)), ?_, ?_⟩
  · simpa only [length_cross, List.length_finRange] using poly.mul poly'
  intro l p
  simp only [List.mem_flatMap, List.mem_map, mem, List.mem_finRange, true_and, Shape.reads]
  exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => eq_comm

theorem finFn (ha : Small L A) (poly : Polynomial n) :
    Small L (fun l => Fin (n l) → A l) := by
  exact ha.fn (fun l => List.finRange (n l)) (by simpa using poly) (fun _ => List.mem_finRange)

theorem addrFn (ha : Small L A) (pn : Polynomial n) (pm : Polynomial m) :
    Small L (fun l => Addr (n l) (m l) → A l) := by
  apply ha.fn (fun l => (List.finRange (n l)).map Sum.inl ++ (List.finRange (m l)).map Sum.inr)
  · simpa using pn.add pm
  intro l i
  cases i <;> simp

theorem bool (L : Nat → BitLayout) : Small L (fun _ => Bool) := by
  exact ⟨fun _ => [id], Polynomial.const 1, fun _ _ => List.mem_singleton⟩

theorem word (L : Nat → BitLayout) (poly : Polynomial n) : Small L (fun l => BitVec (n l)) := by
  refine ⟨fun l => (List.finRange (n l)).map (fun i x => x.getLsbD i.val),
    by simpa using poly, ?_⟩
  intro l p
  simp only [List.mem_map, List.mem_finRange, true_and, Shape.reads]
  exact exists_congr fun _ => eq_comm

theorem fin (poly : Polynomial (fun l => (L l).maxIndex))
    (logbound : ∃ w, Polynomial w ∧ ∀ l, n l ≤ 2 ^ w l) :
    Small L (fun l => Fin (n l)) := by
  obtain ⟨w,pw,hw⟩ := logbound
  refine ⟨fun l => if n l ≤ (L l).maxIndex then
      (List.finRange (n l)).map (fun i x => decide (x = i))
    else (List.finRange ((n l).log2+1)).map (fun i x => x.val.testBit i.val), ?_, ?_⟩
  · refine polynomial_le ((poly.add pw).add (Polynomial.const 1)) (fun l => ?_)
    dsimp only
    split <;> simp only [List.length_map, List.length_finRange]
    · omega
    · have e : (n l).log2 ≤ w l :=
        by
          by_cases hn : n l = 0
          · simp [hn]
          have h := (Nat.le_log2 hn).mp (Nat.le_refl _)
          exact Nat.le_of_not_gt fun hgt =>
            Nat.not_lt_of_ge (Nat.le_trans h (hw l)) (Nat.pow_lt_pow_right (by decide) hgt)
      omega
  intro l p
  simp only [Shape.reads]
  split <;> simp only [List.mem_map, List.mem_finRange, true_and] <;>
    exact exists_congr fun _ => eq_comm


end Small
end Shark.Protocol
