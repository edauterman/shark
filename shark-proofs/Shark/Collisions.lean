import Std

namespace Shark.Collisions

/-- Enumerate the independent uniform tag draws for a table of `n` entries.
    Each sequence of choices occurs once when `tags` has no duplicates. -/
def tables (tags : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => (tables tags n).flatMap fun xs => tags.map (· :: xs)

theorem tables_length (tags : List α) (n : Nat) :
    (tables tags n).length = tags.length ^ n := by
  induction n with
  | zero => simp [tables]
  | succ n ih => simp [tables, List.map_const', ih, Nat.pow_succ, List.sum_replicate_nat]

theorem tables_nodup (tags : List α) (distinct : tags.Nodup) (n : Nat) :
    (tables tags n).Nodup := by
  induction n with
  | zero => simp [tables]
  | succ n ih =>
    apply List.pairwise_flatMap.mpr
    constructor
    · intro xs _
      exact distinct.map _ fun _ _ h e => h (List.cons.inj e).1
    · apply List.Pairwise.imp _ ih
      intro xs ys hne x hx y hy
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
      exact fun h => hne (List.cons.inj h).2

theorem tables_complete (tags xs : List α) (allowed : ∀ x ∈ xs, x ∈ tags) :
    xs ∈ tables tags xs.length := by
  induction xs with
  | nil => simp [tables]
  | cons x xs ih =>
    exact List.mem_flatMap.mpr ⟨xs, ih (fun y hy => allowed y (List.mem_cons_of_mem _ hy)),
      List.mem_map.mpr ⟨x, allowed x (List.mem_cons_self ..), rfl⟩⟩

private theorem entry_length {tags : List α} {n : Nat} {xs : List α}
    (h : xs ∈ tables tags n) : xs.length = n := by
  induction n generalizing xs with
  | zero => simp [tables] at h; simp [h]
  | succ n ih =>
    obtain ⟨tail, ht, extension⟩ := List.mem_flatMap.mp h
    obtain ⟨head, _, rfl⟩ := List.mem_map.mp extension
    simp [ih ht]

/-- Number of tapes on which two entries of the sampled table are equal. -/
def badCount [DecidableEq α] (tags : List α) (n : Nat) : Nat :=
  (tables tags n).countP (fun xs => decide (¬xs.Nodup))

private theorem count_extensions [DecidableEq α] (tags : List α) (distinct : tags.Nodup)
    (tails : List (List α)) (n : Nat) (len : ∀ xs ∈ tails, xs.length = n) :
    (tails.flatMap fun xs => tags.map (· :: xs)).countP (fun xs => decide (¬xs.Nodup)) ≤
      tails.countP (fun xs => decide (¬xs.Nodup)) * tags.length + tails.length * n := by
  induction tails with
  | nil => simp
  | cons xs rest ih =>
    have hrest := ih fun ys hy => len ys (List.mem_cons_of_mem _ hy)
    have hx := len xs (List.mem_cons_self ..)
    rw [List.flatMap_cons, List.countP_append, List.countP_map, List.countP_cons,
      List.length_cons, Nat.succ_mul, Nat.add_mul]
    by_cases ok : xs.Nodup
    · have bound : (tags.filter (fun a => decide (a ∈ xs))).length ≤ xs.length :=
        List.Nodup.length_le_of_subset (distinct.filter _) fun _ h =>
          of_decide_eq_true (List.mem_filter.mp h).2
      rw [← List.countP_eq_length_filter] at bound
      simp [Function.comp_def, List.nodup_cons, ok] at hrest ⊢
      omega
    · have bound := List.countP_le_length (l := tags)
        (p := fun a => decide (¬(a :: xs).Nodup))
      simp only [Function.comp_def, ok, not_false_eq_true, decide_true, ↓reduceIte, Nat.one_mul]
      omega

/-- Number of unordered pairs of positions among the first `n` entries. -/
def pairs : Nat → Nat
  | 0 => 0
  | n + 1 => pairs n + n

theorem birthday [DecidableEq α] (tags : List α) (distinct : tags.Nodup) (n : Nat) :
    badCount tags n * tags.length ≤ pairs n * tags.length ^ n := by
  induction n with
  | zero => simp [badCount, tables, pairs]
  | succ n ih =>
    have step := count_extensions tags distinct (tables tags n) n (fun _ h => entry_length h)
    change badCount tags (n + 1) ≤ badCount tags n * tags.length + (tables tags n).length * n at step
    rw [tables_length] at step
    calc
      _ ≤ (badCount tags n * tags.length + tags.length ^ n * n) * tags.length :=
        Nat.mul_le_mul_right _ step
      _ ≤ (pairs n * tags.length ^ n + tags.length ^ n * n) * tags.length :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right ih _)
      _ = pairs (n+1) * tags.length ^ (n+1) := by
        simp only [pairs, Nat.pow_succ, Nat.add_mul, Nat.mul_assoc]
        ac_rfl

private theorem twice_pairs (n : Nat) : 2 * pairs n = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pairs, Nat.mul_add, ih]
    cases n <;> simp [Nat.add_mul, Nat.mul_add] <;> omega

/-- For `Q` equally likely tag values, at most `n(n−1)/(2Q)` of uniform
    tables collide. The inequality uses exact integer counts and also covers
    zero or one draw. Set `n` to the total number of real and dummy addresses. -/
theorem birthday_bound [DecidableEq α] (tags : List α) (distinct : tags.Nodup) (n : Nat) :
    2 * (badCount tags n * tags.length) ≤ n * (n-1) * (tables tags n).length := by
  rw [tables_length, ← twice_pairs, Nat.mul_assoc]
  exact Nat.mul_le_mul_left 2 (birthday tags distinct n)

end Shark.Collisions
