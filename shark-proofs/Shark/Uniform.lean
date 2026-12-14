import Shark.PrimitiveBoundary
import Shark.PackedSecurity

/-! Uniform laws on finite types: products, bijections, and the largest value
    of a function. Two duplicate-free complete lists of the same type give
    the same mean, so a mean does not depend on how its sample space is listed. -/
namespace Shark.Uniform
open PrimitiveCalls (Law)

theorem sum_perm {as bs : List Rat} (p : as.Perm bs) : as.sum = bs.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap => simp only [List.sum_cons]; grind only
  | trans _ _ ih ij => exact ih.trans ij

/-- A bijection carries the uniform law of one listing to the uniform law of
    any listing of the other type. -/
theorem mean_iso (ea : NonemptyEnumeration A) (eb : NonemptyEnumeration B) (e : Iso A B)
    (G : B → Rat) :
    (Law.uniform ea).mean (fun a => G (e.toFun a)) = (Law.uniform eb).mean G := by
  have perm : (ea.tapes.map e.toFun).Perm eb.tapes := by
    apply (List.perm_ext_iff_of_nodup (ea.nodup.map _ fun _ _ h eq =>
      h (by simpa only [e.left_inv] using congrArg e.invFun eq)) eb.nodup).mpr
    intro b
    exact ⟨fun _ => eb.complete _, fun _ => List.mem_map.mpr ⟨e.invFun b, ea.complete _, e.right_inv b⟩⟩
  have sums := sum_perm (perm.map G)
  have lens := perm.length_eq
  simp only [List.map_map, List.length_map] at sums lens
  simp only [Law.mean, Law.uniform, ← sums, ← lens]
  rfl

/-- The same type listed twice. -/
theorem mean_relist (ea eb : NonemptyEnumeration A) (G : A → Rat) :
    (Law.uniform ea).mean G = (Law.uniform eb).mean G :=
  mean_iso ea eb (Iso.refl A) G

/-- All pairs. -/
def prod (a : NonemptyEnumeration X) (b : NonemptyEnumeration Y) : NonemptyEnumeration (X × Y) where
  tapes := ((Law.uniform a).pair (Law.uniform b)).samples
  positive := ((Law.uniform a).pair (Law.uniform b)).positive
  complete p := List.mem_flatMap.mpr ⟨p.1, a.complete _, List.mem_map.mpr ⟨p.2, b.complete _, rfl⟩⟩
  nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun x _ => b.nodup.map _ (fun _ _ h e => h (congrArg Prod.snd e)), ?_⟩
    apply List.Pairwise.imp _ a.nodup
    intro x y h a ha b hb
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    exact fun e => h (congrArg Prod.fst e)

theorem mean_prod (a : NonemptyEnumeration X) (b : NonemptyEnumeration Y) (F : X × Y → Rat) :
    (Law.uniform (prod a b)).mean F =
      (Law.uniform a).mean fun x => (Law.uniform b).mean fun y => F (x, y) :=
  PrimitiveBoundary.mean_pair (Law.uniform a) (Law.uniform b) F

/-- The image of a listing under a bijection, with its mean. -/
theorem mean_enumerate (e : NonemptyEnumeration A) (f : Iso A B) (G : B → Rat) :
    (Law.uniform (PackedSecurity.enumerate e f)).mean G =
      (Law.uniform e).mean (fun a => G (f.toFun a)) := by
  simp only [Law.mean, Law.uniform, PackedSecurity.enumerate, List.map_map, List.length_map]
  rfl

private theorem list_max (xs : List A) (h : A → Rat) (ne : xs ≠ []) :
    ∃ a ∈ xs, ∀ b ∈ xs, h b ≤ h a := by
  induction xs with
  | nil => exact absurd rfl ne
  | cons x rest ih =>
    cases rest with
    | nil => exact ⟨x, by simp, fun b hb => by simp at hb; rw [hb]; exact Rat.le_refl⟩
    | cons y ys =>
      obtain ⟨a, ha, best⟩ := ih (by simp)
      by_cases c : h a ≤ h x
      · refine ⟨x, by simp, fun b hb => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb
        · exact Rat.le_refl
        · exact Rat.le_trans (best b hb) c
      · refine ⟨a, List.mem_cons_of_mem _ ha, fun b hb => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb
        · exact Rat.le_of_lt (Rat.not_le.mp c)
        · exact best b hb

/-- A function on a finite type attains its largest value. -/
theorem exists_worst (e : NonemptyEnumeration A) (h : A → Rat) : ∃ a, ∀ b, h b ≤ h a := by
  obtain ⟨a, _, best⟩ := list_max e.tapes h (List.ne_nil_of_length_pos e.positive)
  exact ⟨a, fun b => best b (e.complete b)⟩

/-- Two means differ by at most the largest pointwise difference. -/
theorem mean_gap (e : NonemptyEnumeration A) (f g : A → Rat) :
    ∃ a, ((Law.uniform e).mean f - (Law.uniform e).mean g).abs ≤ (f a - g a).abs := by
  obtain ⟨a, best⟩ := exists_worst e (fun b => (f b - g b).abs)
  exact ⟨a, Law.mean_bound _ f g _ best⟩

end Shark.Uniform
