import Shark.TagSetup
import Shark.PrimitiveCalls

namespace Shark.EpochBound

open PrimitiveCalls (Law)

/-- Probability in a keyed experiment with independent uniform setup and
independent protocol/observer coins. The enumeration may order joint coins
arbitrarily; each (protocol tape, observer tape) pair occurs once. -/
def probability (keys : NonemptyEnumeration K) (coins : NonemptyEnumeration (A × R))
    (game : K → A → V) (test : R → V → Bool) :=
  Tags.acceptProbability keys coins id fun u k => test u.2 (game k u.1)

private theorem sum_add (xs : List X) (a b : X → Nat) :
    (xs.map fun x => a x + b x).sum = (xs.map a).sum + (xs.map b).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem count_swap (xs : List X) (ys : List Y) (o : X → Y → Bool) :
    (xs.map fun x => ys.countP (o x)).sum =
    (ys.map fun y => xs.countP (fun x => o x y)).sum := by
  have indicators (p : Y → Bool) :
      (ys.map fun y => if p y then 1 else 0).sum = ys.countP p := by
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [List.map_cons,List.sum_cons,List.countP_cons,ih]; omega
  induction xs with
  | nil => simpa using (indicators (fun _ => false)).symm
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,List.countP_cons,ih,sum_add,indicators]; omega

private theorem sum_div (xs : List X) (f : X → Nat) (d : Rat) :
    (xs.map fun x => (f x : Rat)/d).sum = ((xs.map f).sum : Rat)/d := by
  induction xs with
  | nil => simp [Rat.div_def]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,Rat.natCast_add,ih]
    simp only [Rat.div_def,Rat.add_mul]

private def fraction (e : NonemptyEnumeration X) (p : X → Bool) : Rat :=
  (e.tapes.countP p : Rat)/e.tapes.length

private theorem disintegrate (keys : NonemptyEnumeration K) (coins : NonemptyEnumeration (A×R))
    (game : K → A → V) (test : R → V → Bool) :
    probability keys coins game test =
    (Law.uniform keys).mean (fun k => fraction coins fun u => test u.2 (game k u.1)) := by
  simp only [probability,Tags.acceptProbability,id_eq,Law.uniform,Law.mean,fraction,sum_div]
  rw [count_swap]
  simp only [Rat.natCast_mul,Rat.div_def,Rat.inv_mul_rev]
  grind only

private theorem fraction_bounds (e : NonemptyEnumeration X) (p : X → Bool) :
    0 ≤ fraction e p ∧ fraction e p ≤ 1 := by
  have pos : (0 : Rat) < e.tapes.length := by exact_mod_cast e.positive
  have lo : (0 : Rat) ≤ (e.tapes.countP p : Rat) := by exact_mod_cast Nat.zero_le _
  have hi : (e.tapes.countP p : Rat) ≤ e.tapes.length := by exact_mod_cast List.countP_le_length
  constructor
  · exact Rat.mul_nonneg lo (Rat.le_of_lt (Rat.inv_pos.mpr pos))
  · apply Rat.le_of_mul_le_mul_right _ pos
    simpa [fraction,Rat.div_mul_cancel (Rat.ne_of_gt pos)] using hi

private def indicator (b : Bool) : Rat := if b then 1 else 0

private theorem mean_indicator (keys : NonemptyEnumeration K) (bad : K → Bool) :
    (Law.uniform keys).mean (fun k => indicator (bad k)) = TagSetup.badProbability keys bad := by
  unfold Law.mean Law.uniform TagSetup.badProbability
  congr 1
  change (keys.tapes.map (fun k => indicator (bad k))).sum = (keys.tapes.countP bad : Rat)
  induction keys.tapes with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.countP_cons,ih]
    cases h : bad x <;>
      simp only [indicator,↓reduceIte,Bool.false_eq_true,Rat.natCast_add] <;> grind only

private theorem mean_add (keys : NonemptyEnumeration K) (f g : K → Rat) :
    (Law.uniform keys).mean (fun x => f x + g x) =
      (Law.uniform keys).mean f + (Law.uniform keys).mean g := by
  have add (xs : List K) : (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
    induction xs with
    | nil => simp [Rat.zero_add]
    | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; grind only
  simp only [Law.mean,Law.uniform,add,Rat.div_def,Rat.add_mul]

private theorem same_fraction (a : NonemptyEnumeration (A×R)) (b : NonemptyEnumeration (B×R))
    (f : A → V) (g : B → V) (eq : UniformEquivalent f g) (test : R → V → Bool) :
    fraction a (fun u => test u.2 (f u.1)) = fraction b (fun u => test u.2 (g u.1)) := by
  obtain ⟨e,h⟩ := eq
  have joint : UniformEquivalent (fun u : A×R => test u.2 (f u.1))
      (fun u : B×R => test u.2 (g u.1)) := ⟨e.prod (Iso.refl _),fun u => congrArg (test u.2) (h u.1)⟩
  have num := joint.eventCount_eq a.tapes b.tapes a.nodup b.nodup a.complete b.complete id
  have den := joint.eventCount_eq a.tapes b.tapes a.nodup b.nodup a.complete b.complete (fun _ => true)
  simp only [List.countP_true] at den
  simp only [id_eq] at num
  simp only [fraction,num,den]

/-- The raw and normalized arithmetic tapes need not be the same type or
carry the same enumeration. On a bad setup their views may differ arbitrarily.
The error is exactly bounded by the probability of bad keyed setup. -/
theorem change_on_good (keys : NonemptyEnumeration K) (a : NonemptyEnumeration (A×R))
    (b : NonemptyEnumeration (B×R)) (raw : K → A → V) (norm : K → B → V)
    (bad : K → Bool) (couple : ∀ k, bad k = false → UniformEquivalent (raw k) (norm k))
    (test : R → V → Bool) :
    (probability keys a raw test - probability keys b norm test).abs ≤
      TagSetup.badProbability keys bad := by
  let x k := fraction a (fun u => test u.2 (raw k u.1))
  let y k := fraction b (fun u => test u.2 (norm k u.1))
  have point k : x k ≤ y k + indicator (bad k) ∧ y k ≤ x k + indicator (bad k) := by
    cases hb : bad k with
    | false =>
      have h := same_fraction a b (raw k) (norm k) (couple k hb) test
      change x k = y k at h
      simp [indicator,h,Rat.add_zero]
    | true =>
      have hx : 0 ≤ x k ∧ x k ≤ 1 := fraction_bounds _ _
      have hy : 0 ≤ y k ∧ y k ≤ 1 := fraction_bounds _ _
      simp only [indicator,↓reduceIte]; constructor <;> grind only
  have hxy := (Law.uniform keys).mean_mono _ _ (fun k => (point k).1)
  have hyx := (Law.uniform keys).mean_mono _ _ (fun k => (point k).2)
  rw [mean_add,mean_indicator] at hxy hyx
  rw [disintegrate,disintegrate]
  change ((Law.uniform keys).mean x - (Law.uniform keys).mean y).abs ≤ _
  unfold Rat.abs; split <;> grind only

theorem transfer (keys : NonemptyEnumeration K) (a : NonemptyEnumeration (A×R))
    (b : NonemptyEnumeration (B×R)) (raw : K → A → V) (norm : K → B → V)
    (bad : K → Bool) (couple : ∀ k, bad k = false → UniformEquivalent (raw k) (norm k))
    (test : R → V → Bool) (simProb loss : Rat)
    (bound : (probability keys b norm test - simProb).abs ≤ loss) :
    (probability keys a raw test - simProb).abs ≤ TagSetup.badProbability keys bad + loss := by
  have first := change_on_good keys a b raw norm bad couple test
  unfold Rat.abs at first bound ⊢
  split at first <;> split at bound <;> split <;> grind only

/-- A nonnegative advantage is negligible if its product by each polynomial
c*k^d is eventually at most one. -/
def NegligibleRate (f : Nat → Rat) : Prop :=
  ∀ d c : Nat, ∃ N, ∀ k ≥ N, f k * ((k^d : Nat) : Rat) * c ≤ 1

theorem negligible_transfer (adv bad loss : Nat → Rat)
    (h : ∀ k, adv k ≤ bad k + loss k) (hb : NegligibleRate bad) (hl : NegligibleRate loss) :
    NegligibleRate adv := by
  intro d c
  obtain ⟨N,hb⟩ := hb d (c+c)
  obtain ⟨M,hl⟩ := hl d (c+c)
  refine ⟨max N M,fun k hk => ?_⟩
  have hb' := hb k (Nat.le_trans (Nat.le_max_left ..) hk)
  have hl' := hl k (Nat.le_trans (Nat.le_max_right ..) hk)
  have hp : (0:Rat) ≤ ((k^d : Nat) : Rat) := by exact_mod_cast Nat.zero_le _
  have hc : (0:Rat) ≤ c := by exact_mod_cast Nat.zero_le _
  have total := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right (h k) hp) hc
  simp only [Rat.natCast_add,Rat.add_mul,Rat.mul_add] at *
  grind only

end Shark.EpochBound
