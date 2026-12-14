import Shark.SecurityTheorem
import Shark.Circuits

/-! When the birthday bound in the block-store theorem is negligible.

    The bound is three times the pair-collision bound for n+m labels drawn
    from the actual alphabet. These checks concern the stated upper bound.
    A failure of that sufficient condition does not imply an attack. -/
namespace Shark.SecurityTheorem
open EpochBound (NegligibleRate)
open Circuits (Polynomial)

/-- Clear the positive denominator in the exact birthday bound. -/
theorem birthday_scaled_iff (x : Parameters) (l d c : Nat) :
    birthday x * ((l^d : Nat) : Rat) * c ≤ 1 ↔
      3 * ((x.n+x.m) * (x.n+x.m-1)) * l^d * c ≤ 2 * x.alphabet.tapes.length := by
  let q := 2 * x.alphabet.tapes.length
  have pos : (0 : Rat) < q := Rat.natCast_pos.mpr (Nat.mul_pos (by decide) x.alphabet.positive)
  have clear (a : Rat) : a ≤ 1 ↔ a * q ≤ q := by
    constructor
    · intro h
      simpa only [Rat.one_mul] using Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt pos)
    · intro h
      exact Rat.le_of_mul_le_mul_right (by rwa [Rat.one_mul]) pos
  have cancel (a b r : Rat) : 3 * (a / q) * b * r * q = 3 * a * b * r := by
    calc
      _ = 3 * (a / q * q) * b * r := by
        rw [Rat.mul_assoc _ r, Rat.mul_comm r, ← Rat.mul_assoc, Rat.mul_assoc _ b,
          Rat.mul_comm b, ← Rat.mul_assoc, Rat.mul_assoc 3]
      _ = _ := by rw [Rat.div_mul_cancel (Rat.ne_of_gt pos)]
  rw [clear, birthday, TagSetup.birthdayRate, cancel, ← Rat.natCast_le_natCast]
  simp only [Rat.natCast_mul, Rat.natCast_ofNat, q]

variable {x : Nat → Parameters}

/-- Every polynomial must eventually fit in the label range on parameters
    with at least two coordinates. At zero or one coordinate the bound is zero. -/
theorem birthday_requires_growth (small : NegligibleRate (fun l => birthday (x l))) :
    ∀ c d : Nat, ∃ N, ∀ l ≥ N, 2 ≤ (x l).n + (x l).m →
      c * (l+1)^d ≤ (x l).alphabet.tapes.length := by
  intro c d
  obtain ⟨N, h⟩ := small d (c * 2^d)
  refine ⟨max 1 N, fun l hl enough => ?_⟩
  have scaled := (birthday_scaled_iff _ _ _ _).mp (h l (by omega))
  let t := (x l).n + (x l).m
  have two : 2 * 1 ≤ t * (t-1) := Nat.mul_le_mul enough (by dsimp [t]; omega)
  have lower := Nat.mul_le_mul_right (l^d * (c * 2^d)) (show 2 ≤ 3 * (t * (t-1)) by omega)
  rw [Nat.mul_assoc (3 * _)] at scaled
  calc
    c * (l+1)^d ≤ c * (2*l)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d)
    _ = l^d * (c * 2^d) := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ _ := by dsimp [t] at lower; omega

/-- A fixed alphabet cannot meet the birthday hypothesis for a nontrivial
    interval, even if the fixed alphabet is very large. -/
theorem birthday_not_negligible_of_bounded {B start : Nat}
    (bounded : ∀ l ≥ start, (x l).alphabet.tapes.length ≤ B)
    (nontrivial : ∀ l ≥ start, 2 ≤ (x l).n + (x l).m) :
    ¬ NegligibleRate (fun l => birthday (x l)) := by
  intro small
  obtain ⟨N,h⟩ := birthday_requires_growth small (B+1) 0
  have bad := Nat.le_trans
    (h (max start N) (Nat.le_max_right ..) (nontrivial _ (Nat.le_max_left ..)))
    (bounded _ (Nat.le_max_left ..))
  simp only [Nat.pow_zero, Nat.mul_one] at bad
  exact Nat.not_succ_le_self B bad

/-- The public label map embeds the alphabet into the tag ring. -/
theorem alphabet_le_tag_range (x : Parameters) : x.alphabet.tapes.length ≤ x.p + 1 := by
  have nd : (x.alphabet.tapes.map x.store.label).Nodup :=
    x.alphabet.nodup.map x.store.label (fun _ _ ne eq => ne (x.store.label_injective eq))
  have sub : x.alphabet.tapes.map x.store.label ⊆ List.finRange (x.p + 1) :=
    fun a _ => List.mem_finRange a
  simpa only [List.length_map, List.length_finRange] using nd.length_le_of_subset sub

/-- In particular a fixed-width tag ring fails the same hypothesis, even
    if the embedded alphabet varies with the security parameter. -/
theorem birthday_not_negligible_of_fixed_tag_width {bits start : Nat}
    (width : ∀ l ≥ start, (x l).p + 1 ≤ 2^bits)
    (nontrivial : ∀ l ≥ start, 2 ≤ (x l).n + (x l).m) :
    ¬ NegligibleRate (fun l => birthday (x l)) :=
  birthday_not_negligible_of_bounded
    (fun l hl => Nat.le_trans (alphabet_le_tag_range (x l)) (width l hl)) nontrivial

/-- The same obstruction holds for any polynomial-size alphabet. -/
theorem birthday_not_negligible_of_polynomial {start : Nat}
    (bounded : Polynomial fun l => (x l).alphabet.tapes.length)
    (nontrivial : ∀ l ≥ start, 2 ≤ (x l).n + (x l).m) :
    ¬ NegligibleRate (fun l => birthday (x l)) := by
  intro small
  obtain ⟨a,z,bound⟩ := bounded
  obtain ⟨N,h⟩ := birthday_requires_growth small (a+1) z
  have bad := Nat.le_trans
    (h (max start N) (Nat.le_max_right ..) (nontrivial _ (Nat.le_max_left ..))) (bound _)
  exact Nat.not_le_of_gt
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self a) (Nat.pow_pos (Nat.succ_pos _))) bad

/-- For polynomially many coordinates the range condition is also sufficient. -/
theorem birthday_negligible_iff (coords : Polynomial fun l => (x l).n + (x l).m) :
    NegligibleRate (fun l => birthday (x l)) ↔
      ∀ c d : Nat, ∃ N, ∀ l ≥ N, 2 ≤ (x l).n + (x l).m →
        c * (l+1)^d ≤ (x l).alphabet.tapes.length := by
  refine ⟨birthday_requires_growth, ?_⟩
  intro growth d c
  obtain ⟨a,z,bound⟩ := coords
  obtain ⟨N,h⟩ := growth (3 * (a*a) * c) (z+z+d)
  refine ⟨N, fun l hl => (birthday_scaled_iff _ _ _ _).mpr ?_⟩
  by_cases enough : 2 ≤ (x l).n + (x l).m
  · calc
      _ ≤ 3 * ((a*(l+1)^z) * (a*(l+1)^z)) * (l+1)^d * c := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _
          (Nat.mul_le_mul (bound l) (Nat.le_trans (Nat.sub_le ..) (bound l))))
          (Nat.pow_le_pow_left (Nat.le_succ l) d))
      _ = 3 * (a*a) * c * (l+1)^(z+z+d) := by simp only [Nat.pow_add]; ac_rfl
      _ ≤ _ := Nat.le_trans (h l hl enough) (Nat.le_mul_of_pos_left _ (by decide))
  · simp [show (x l).n + (x l).m - 1 = 0 by omega]

/-- An explicit threshold beyond which a linear number of bits suffices
    to represent any fixed polynomial number of values. -/
theorem polynomial_le_two_pow (c d l : Nat)
    (hl : max c ((2*(d+1)) * (2*(d+1))) ≤ l) : c * (l+1)^d ≤ 2^l := by
  let b := 2 * (d+1)
  let t := l / b
  have pos : 0 < b := by dsimp [b]; omega
  have big : b ≤ t := (Nat.le_div_iff_mul_le pos).mpr (Nat.le_trans (Nat.le_max_right ..) hl)
  have exp : t+1 ≤ 2^t := Nat.lt_two_pow_self
  have sub : l+1 ≤ 2^(2*t) := by
    calc
      _ ≤ b * (t+1) := Nat.lt_mul_div_succ l pos
      _ ≤ 2^t * 2^t := Nat.mul_le_mul (by omega) exp
      _ = _ := by rw [Nat.two_mul, Nat.pow_add]
  calc
    _ ≤ (l+1)^(d+1) := by rw [Nat.pow_succ, Nat.mul_comm c]; exact Nat.mul_le_mul_left _ (by omega)
    _ ≤ (2^(2*t))^(d+1) := Nat.pow_le_pow_left sub _
    _ = 2^(b*t) := by rw [← Nat.pow_mul]; congr 1; dsimp [b]; ac_rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_div_le l b)

/-- In particular, an alphabet of at least 2^λ elements suffices. -/
theorem birthday_negligible_of_exponential {start : Nat}
    (coords : Polynomial fun l => (x l).n + (x l).m)
    (large : ∀ l ≥ start, 2^l ≤ (x l).alphabet.tapes.length) :
    NegligibleRate (fun l => birthday (x l)) := by
  apply (birthday_negligible_iff coords).mpr
  intro c d
  refine ⟨max start (max c ((2*(d+1)) * (2*(d+1)))), fun l hl _ => ?_⟩
  exact Nat.le_trans (polynomial_le_two_pow c d l (by omega)) (large l (by omega))

end Shark.SecurityTheorem
