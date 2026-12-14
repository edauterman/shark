import Shark.Iso

/-! Finite-game interface for the computational reduction. The primitive
    transitions are hypotheses. Exact couplings are proofs about samplers. -/

namespace Shark.Bounds

/-- Number of equiprobable outcomes at each security parameter. -/
structure Sizes where
  size : Nat → Nat
  positive : ∀ k, 0 < size k

/-- Games compared with one another have a common denominator. Each game may
    use its own tape type and enumeration (padding independent coins is allowed). -/
structure Game (S : Sizes) (View : Nat → Type) where
  Tape : Nat → Type
  tapes : ∀ k, List (Tape k)
  nodup : ∀ k, (tapes k).Nodup
  complete : ∀ k x, x ∈ tapes k
  length_eq : ∀ k, (tapes k).length = S.size k
  sample : ∀ k, Tape k → View k

/-- An observer can use fresh uniform coins independent of the game tape. -/
structure Observer (View : Nat → Type) where
  randomness : Sizes
  test : ∀ k, Fin (randomness.size k) → View k → Bool

variable {S : Sizes} {V : Nat → Type}

def accepts (g : Game S V) (D : Observer V) (k : Nat) : Nat :=
  ((List.finRange (D.randomness.size k)).map fun r =>
    (g.tapes k).countP (fun x => D.test k r (g.sample k x))).sum

/-- Absolute difference in accepting tape pairs. Divide by
    `S.size k * D.randomness.size k` to obtain the probability advantage. -/
def advantage (g h : Game S V) (D : Observer V) (k : Nat) : Nat :=
  (accepts g D k - accepts h D k) + (accepts h D k - accepts g D k)

theorem advantage_triangle (g h t : Game S V) (D : Observer V) (k : Nat) :
    advantage g t D k ≤ advantage g h D k + advantage h t D k := by
  unfold advantage
  omega

theorem accepts_of_coupling (g h : Game S V)
    (coupled : ∀ k, UniformEquivalent (g.sample k) (h.sample k))
    (D : Observer V) (k : Nat) : accepts g D k = accepts h D k := by
  have perCoin (r : Fin (D.randomness.size k)) :=
    (coupled k).eventCount_eq (g.tapes k) (h.tapes k) (g.nodup k) (h.nodup k)
      (g.complete k) (h.complete k) (D.test k r)
  simp only [accepts, perCoin]

/-- The fraction `numerator k / denominator k` is eventually at most
    `1 / (c * k^d)` for every positive constant and every fixed degree.
    Cross multiplication avoids rounding probabilities to machine numbers. -/
def Negligible (denominator numerator : Nat → Nat) : Prop :=
  ∀ d c : Nat, ∃ K, ∀ k ≥ K, (numerator k * k^d) * c ≤ denominator k

theorem Negligible.mono {den f g : Nat → Nat} (hg : Negligible den g)
    (hfg : ∀ k, f k ≤ g k) : Negligible den f := by
  intro d c
  obtain ⟨K, h⟩ := hg d c
  exact ⟨K, fun k hk => Nat.le_trans
    (Nat.mul_le_mul_right c (Nat.mul_le_mul_right (k^d) (hfg k))) (h k hk)⟩

/-- Binary closure suffices to iterate the argument for any fixed finite sum. -/
theorem Negligible.add {den f g : Nat → Nat} (hf : Negligible den f)
    (hg : Negligible den g) : Negligible den (fun k => f k + g k) := by
  intro d c
  obtain ⟨Kf, h₁⟩ := hf d (c + c)
  obtain ⟨Kg, h₂⟩ := hg d (c + c)
  refine ⟨max Kf Kg, fun k hk => ?_⟩
  have hf' := h₁ k (Nat.le_trans (Nat.le_max_left ..) hk)
  have hg' := h₂ k (Nat.le_trans (Nat.le_max_right ..) hk)
  simp only [Nat.mul_add] at hf' hg'
  simp only [Nat.add_mul]
  omega

/-- Supply the computational model's efficient observers as a predicate.
    The view type may contain all coins and messages of the corrupted
    server and colluding clients. -/
def ComputationallyIndistinguishable (efficient : Observer V → Prop)
    (g h : Game S V) : Prop :=
  ∀ D, efficient D →
    Negligible (fun k => S.size k * D.randomness.size k) (advantage g h D)

/-- A primitive challenge may include auxiliary randomness for the surrounding
    protocol. Its deterministic continuation constructs the full joint view. -/
def Game.map {P : Nat → Type} (g : Game S P) (finish : ∀ k, P k → V k) : Game S V :=
  { g with sample := fun k x => finish k (g.sample k x) }

def Observer.pullback {P : Nat → Type} (D : Observer V) (finish : ∀ k, P k → V k) : Observer P :=
  { D with test := fun k r x => D.test k r (finish k x) }

/-- A lossless reduction from one hybrid transition to a primitive challenge.
    Couple the hybrid games to the same continuation of the two challenge
    games, and verify the continuation preserves efficient distinguishers. -/
theorem primitive_reduction {P : Nat → Type} (a b : Game S V) (p₀ p₁ : Game S P)
    (finish : ∀ k, P k → V k) (efficientV : Observer V → Prop) (efficientP : Observer P → Prop)
    (closed : ∀ D, efficientV D → efficientP (D.pullback finish))
    (h₀ : ∀ k, UniformEquivalent (a.sample k) ((p₀.map finish).sample k))
    (h₁ : ∀ k, UniformEquivalent (b.sample k) ((p₁.map finish).sample k))
    (primitiveSecurity : ComputationallyIndistinguishable efficientP p₀ p₁) :
    ComputationallyIndistinguishable efficientV a b := by
  intro D hD
  have left k := accepts_of_coupling _ _ h₀ D k
  have right k := accepts_of_coupling _ _ h₁ D k
  have eqAdv : advantage a b D = advantage p₀ p₁ (D.pullback finish) := by
    funext k
    simp only [advantage, left, right]
    rfl
  rw [eqAdv]
  exact primitiveSecurity _ (closed D hD)

private theorem count_le_outside_bad {α : Type} (xs : List α) (p q bad : α → Bool)
    (agree : ∀ x, bad x = false → p x = q x) :
    xs.countP p ≤ xs.countP q + xs.countP bad := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons]
    cases hb : bad x with
    | false => rw [agree x hb]; cases q x <;> simp <;> omega
    | true => cases p x <;> cases q x <;> simp <;> omega

private theorem sum_le_with_error {α : Type} (xs : List α) (f g : α → Nat) (e : Nat)
    (h : ∀ x, f x ≤ g x + e) :
    (xs.map f).sum ≤ (xs.map g).sum + xs.length * e := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- Identical-until-bad bound for the collision transition. Supply a joint
    tape and prove the two transcripts agree on all collision-free tapes.
    The observer's extra coin count cancels from the probability bound. -/
theorem advantage_of_bad (g : Game S V) (alt : ∀ k, g.Tape k → V k)
    (bad : ∀ k, g.Tape k → Bool) (agree : ∀ k x, bad k x = false → g.sample k x = alt k x)
    (D : Observer V) (k : Nat) :
    advantage g {g with sample := alt} D k ≤ D.randomness.size k * (g.tapes k).countP (bad k) := by
  let subtotal (a : g.Tape k → V k) (r : Fin (D.randomness.size k)) :=
    (g.tapes k).countP (fun x => D.test k r (a x))
  let coins := List.finRange (D.randomness.size k)
  have oneSide (a b : g.Tape k → V k) (hab : ∀ x, bad k x = false → a x = b x) :
      (coins.map (subtotal a)).sum ≤ (coins.map (subtotal b)).sum +
        D.randomness.size k * (g.tapes k).countP (bad k) := by
    have h := sum_le_with_error coins (subtotal a) (subtotal b) ((g.tapes k).countP (bad k))
      fun r => count_le_outside_bad (g.tapes k) _ _ (bad k)
        (fun x hx => congrArg (D.test k r) (hab x hx))
    simpa only [coins, List.length_finRange] using h
  have forward := oneSide (g.sample k) (alt k) (agree k)
  have backward := oneSide (alt k) (g.sample k) fun x hx => (agree k x hx).symm
  change ((coins.map (subtotal (g.sample k))).sum - (coins.map (subtotal (alt k))).sum) +
    ((coins.map (subtotal (alt k))).sum - (coins.map (subtotal (g.sample k))).sum) ≤ _
  omega

/-- Ordered games for one corruption case and its joint view. The caller
    supplies the actual games, primitive reductions and collision estimate. -/
structure Hybrids (S : Sizes) (V : Nat → Type) where
  concrete : Game S V
  idealMPC : Game S V
  randomTags : Game S V
  freshMasks : Game S V
  collisionFree : Game S V
  simulator : Game S V

theorem hybrid_advantage_bound (H : Hybrids S V)
    (exactSimulation : ∀ k, UniformEquivalent (H.collisionFree.sample k) (H.simulator.sample k))
    (D : Observer V) (k : Nat) :
    advantage H.concrete H.simulator D k ≤
      advantage H.concrete H.idealMPC D k + advantage H.idealMPC H.randomTags D k +
      advantage H.randomTags H.freshMasks D k + advantage H.freshMasks H.collisionFree D k := by
  have h₁ := advantage_triangle H.concrete H.idealMPC H.simulator D k
  have h₂ := advantage_triangle H.idealMPC H.randomTags H.simulator D k
  have h₃ := advantage_triangle H.randomTags H.freshMasks H.simulator D k
  have h₄ := accepts_of_coupling _ _ exactSimulation D k
  have last : advantage H.freshMasks H.simulator D k =
      advantage H.freshMasks H.collisionFree D k := by simp only [advantage, h₄]
  omega

/-- Conditional computational security. Every primitive assumption concerns
    one adjacent change; the last transition is an exact tape coupling. -/
theorem hybrid_security (H : Hybrids S V) (efficient : Observer V → Prop)
    (secureMPC : ComputationallyIndistinguishable efficient H.concrete H.idealMPC)
    (prf : ComputationallyIndistinguishable efficient H.idealMPC H.randomTags)
    (responsePRG : ComputationallyIndistinguishable efficient H.randomTags H.freshMasks)
    (collisions : ComputationallyIndistinguishable efficient H.freshMasks H.collisionFree)
    (exactSimulation : ∀ k, UniformEquivalent (H.collisionFree.sample k) (H.simulator.sample k)) :
    ComputationallyIndistinguishable efficient H.concrete H.simulator := by
  intro D hD
  have total := (((secureMPC D hD).add (prf D hD)).add (responsePRG D hD)).add (collisions D hD)
  exact total.mono (hybrid_advantage_bound H exactSimulation D)

end Shark.Bounds
