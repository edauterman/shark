import Shark.HistoryBounds

/-! Faithfulness of Boolean view representations.

    Products expose the fields of both components and arrays expose each
    entry. The record proofs below check the concrete field projections
    in `ProtocolShapes`. For lists we only need the reachable length bound
    proved in `HistoryBounds`. -/
namespace Shark.Protocol
open Circuits (Shape)
open Nand (BitLayout)
open StashDPF (Tag Word Party Answer Generator Evaluator Handoff WireView)
open ArithmeticWire (Triple GateWire SelectorWire DealerView)
open SecurityTheorem (Role)
open Channels (Known)

/-- The only abstract leaf representations appearing in final server
    views. The stash and padding keys are held as tag-ring shares. -/
structure LeafSeparation (M : Model) (L : BitLayout) : Prop where
  labels : Separates L M.G
  db : Separates L M.D
  seed : Separates L M.Seed
  tagKey : Separates L M.tagDPF.Key
  wordKey : Separates L M.wordDPF.Key
  tagCoins : Separates L M.tagDPF.Coins
  wordCoins : Separates L M.wordDPF.Coins

variable {L : BitLayout} {M : Model} {A B : Type}

/-- Pointwise version of `Separates` for comparing views whose histories
    are bounded. Arbitrary lists need not be distinguishable. -/
private def SeparateAt (L : BitLayout) {A : Type} [Shape A] (x y : A) : Prop :=
  (∀ p, Shape.reads L p → p x = p y) → x = y

namespace SeparateAt

private theorem prod [Shape A] [Shape B] {x y : A × B}
    (ha : SeparateAt L x.1 y.1) (hb : SeparateAt L x.2 y.2) : SeparateAt L x y := by
  intro h
  exact Prod.ext (ha fun p hp => h (fun z => p z.1) (.inl ⟨p, hp, rfl⟩))
    (hb fun p hp => h (fun z => p z.2) (.inr ⟨p, hp, rfl⟩))

private theorem array [Shape B] {x y : A → B}
    (h : ∀ i, SeparateAt L (x i) (y i)) : SeparateAt L x y := by
  intro same
  exact funext fun i => h i fun g hg => same _ ⟨i, g, hg, rfl⟩

private theorem via [Shape B] {f : A → B} {x y : A}
    (h : SeparateAt L (f x) (f y)) (hf : ∀ a b, f a = f b → a = b) :
    @SeparateAt L A (Shape.via f) x y := by
  intro he
  exact hf _ _ (h fun p hp => he _ ⟨p, hp, rfl⟩)

end SeparateAt

namespace Separates

theorem via [Shape B] {f : A → B} (h : Separates L B)
    (hf : ∀ a b, f a = f b → a = b) : @Separates L A (Shape.via f) :=
  fun _ _ => SeparateAt.via (h _ _) hf

theorem array [Shape B] (h : Separates L B) : Separates L (A → B) :=
  fun _ _ => SeparateAt.array fun _ => h _ _

theorem bool : Separates L Bool := fun _ _ same => same id rfl

theorem option [s : Shape A] (h : Separates L A) (present : s.presence L = true) :
    Separates L (Option A) := by
  intro x y same
  have tag := same Option.isSome (.inl ⟨present, rfl⟩)
  cases x <;> cases y
  · rfl
  · contradiction
  · contradiction
  · exact congrArg some (h _ _ fun g hg => same _ (.inr ⟨g, hg, rfl⟩))

theorem sum [Shape A] [Shape B] (ha : Separates L A) (hb : Separates L B) :
    Separates L (A ⊕ B) := by
  intro x y same
  have tag := same _ (.inl rfl)
  cases x <;> cases y
  · exact congrArg Sum.inl (ha _ _ fun g hg => same _ (.inr (.inl ⟨g, hg, rfl⟩)))
  · contradiction
  · contradiction
  · exact congrArg Sum.inr (hb _ _ fun g hg => same _ (.inr (.inr ⟨g, hg, rfl⟩)))

theorem iso [Shape A] [Shape B] (hb : Separates L B) : Separates L (Iso A B) := by
  intro x y same
  apply Iso.ext
  intro i
  apply hb
  intro g hg
  exact same _ ⟨fun t => g (t.1 i), .inl ⟨_, ⟨i, g, hg, rfl⟩, rfl⟩, rfl⟩

variable {k w p n m : Nat}

private theorem party : Separates L Party := by
  apply via
  · exact bool.prod bool
  · intro x y; cases x <;> cases y <;> simp

private theorem answer : Separates L (Answer p w) := by
  apply via
  · exact (fin _).prod ((word _).prod (word _))
  · intro x y; cases x; cases y; simp

private theorem handoff : Separates L (Handoff w) := by
  apply via
  · exact ((word _).prod ((word _).prod (word _))).sum (word _)
  · intro x y; cases x <;> cases y <;> simp

private theorem client : Separates L (ShareClientView k w) := by
  apply via
  · repeat' first | apply prod | apply word
  · intro x y; cases x; cases y; simp

private theorem server : Separates L (ShareServerView k w) := by
  apply via
  · apply option
    · repeat' first | apply prod | apply bool | apply word
    · rfl
  · intro x y; cases x <;> cases y <;> simp

private theorem shares : Separates L (ShareView k w) := by
  apply via
  · exact server.prod (client.option rfl)
  · intro x y; cases x; cases y; simp

private theorem gate [Shape A] (h : Separates L A) : Separates L (GateWire A) := by
  apply via
  · repeat' first | apply prod | exact h
  · intro x y; cases x; cases y; simp

private theorem triple [Shape A] (h : Separates L A) : Separates L (Triple A) := by
  apply via
  · repeat' first | apply prod | exact h
  · intro x y; cases x; cases y; simp

private theorem selector [Shape A] (h : Separates L A) : Separates L (SelectorWire A) := by
  apply via
  · exact h.gate.prod (h.gate.prod (h.prod h))
  · intro x y; cases x; cases y; simp

private theorem dealer [Shape A] (h : Separates L A) : Separates L (DealerView A k w) := by
  apply via
  · have pair := h.triple.prod h.triple
    exact (pair.prod pair).prod (h.prod ((word _).triple.prod (client.option rfl)))
  · intro x y; cases x; cases y; simp

private theorem rss [Shape A] (h : Separates L A) : Separates L (RSSWire.View A) := by
  apply via
  · repeat' first | apply prod | exact h
  · intro x y; cases x; cases y; simp

private theorem dataSetup : Separates L (AppendixB.DataSetup n m p w) := by
  apply via
  · repeat' first | apply prod | apply array | apply fin | apply word
  · intro x y; cases x; cases y; simp

private theorem known [Shape A] (h : Separates L A) : Separates L (Known A) := by
  apply via
  · exact h.prod h
  · intro x y; cases x; cases y; simp

private theorem layout : Separates L (Layout n m) :=
  iso ((fin _).sum (fin _))

end Separates

namespace LeafSeparation
open Separates

private theorem generator (s : LeafSeparation M L) :
    Separates L (Generator M.tagDPF M.wordDPF) := by
  apply via
  · have key := s.tagKey.prod s.wordKey
    exact ((fin _).prod (fin _)).prod ((s.tagCoins.prod s.wordCoins).prod (key.prod key))
  · intro x y; cases x; cases y; simp

private theorem evaluator (s : LeafSeparation M L) :
    Separates L (Evaluator M.tagDPF M.wordDPF) := by
  apply via
  · exact ((fin _).prod (fin _)).prod ((fin _).prod ((s.tagKey.prod s.wordKey).prod answer))
  · intro x y; cases x; cases y; simp

private theorem wire (s : LeafSeparation M L) {x y : WireView M.tagDPF M.wordDPF}
    (rows : x.rows = y.rows) : SeparateAt L x y := by
  apply SeparateAt.via
  · apply SeparateAt.prod (party _ _)
    apply SeparateAt.prod (((fin _).prod (fin _)) _ _)
    apply SeparateAt.prod (fun _ => rows)
    exact (s.generator.prod (s.evaluator.prod (s.evaluator.prod
      (handoff.prod (answer.option rfl))))) _ _
  · intro a b; cases a; cases b; simp

private theorem dataSlot (s : LeafSeparation M L)
    {x y : AppendixB.DataSlot M.tagDPF M.wordDPF M.k}
    (rows : x.lookup.rows = y.lookup.rows) : SeparateAt L x y := by
  apply SeparateAt.via
  · apply SeparateAt.prod (word _ _ _)
    apply SeparateAt.prod (fin _ _ _)
    apply SeparateAt.prod (fin _ _ _)
    apply SeparateAt.prod ((fin _).rss _ _)
    apply SeparateAt.prod ((word _).rss _ _)
    apply SeparateAt.prod (s.wire rows)
    exact ((fin _).selector.prod ((fin _).selector.prod ((word _).gate.prod shares))) _ _
  · intro a b; cases a; cases b; simp

private theorem vectorSlot (s : LeafSeparation M L)
    {x y : VectorEpoch.Slot M.tagDPF M.wordDPF M.k}
    (rows : x.scan.rows = y.scan.rows) : SeparateAt L x y := by
  apply SeparateAt.via
  · apply SeparateAt.prod ((word _).rss _ _)
    apply SeparateAt.prod (s.wire rows)
    exact ((word _).gate.prod shares) _ _
  · intro a b; cases a; cases b; simp

/-- All the structured fields of a real server view are recoverable from
    their Boolean reads once the seven abstract leaf representations
    separate values. The length hypotheses hold even on collisions. -/
theorem full (s : LeafSeparation M L) (r : Role) (width : M.m ≤ L.maxList)
    {x y : Known M.Seed × Full M r}
    (hx : ∀ j i, (History.rows r x.2 j i).length ≤ M.m)
    (hy : ∀ j i, (History.rows r y.2 j i).length ≤ M.m)
    (same : ∀ g, Shape.reads L g → g x = g y) : x = y := by
  have rows (j : Option (Fin M.d)) (i : Fin M.m) :=
    History.rows_eq_of_view_reads r j i (Nat.le_trans (hx j i) width)
      (Nat.le_trans (hy j i) width) same
  suffices sep : SeparateAt L x y from sep same
  apply SeparateAt.prod (s.seed.known _ _)
  cases r with
  | data side =>
    apply SeparateAt.prod
    · apply SeparateAt.prod (s.labels.array _ _)
      apply SeparateAt.prod (Separates.dataSetup _ _)
      exact SeparateAt.array fun i => s.dataSlot (rows none i)
    · apply SeparateAt.array
      intro j
      apply SeparateAt.prod ((word _).array _ _)
      exact SeparateAt.array fun i => s.vectorSlot (rows (some j) i)
  | dealer =>
    apply SeparateAt.prod
    · exact ((fin _).prod ((word _).array.prod (fin _).array)) _ _
    apply SeparateAt.prod
    · apply SeparateAt.prod (s.db _ _)
      apply SeparateAt.prod (layout _ _)
      apply SeparateAt.array
      intro i
      apply SeparateAt.prod ((fin _).rss _ _)
      apply SeparateAt.prod ((word _).rss _ _)
      apply SeparateAt.prod (s.wire (rows none i))
      exact (fin _).dealer _ _
    · apply SeparateAt.array
      intro j
      apply SeparateAt.prod (((word _).prod (word _)).array _ _)
      apply SeparateAt.array
      intro i
      apply SeparateAt.prod ((word _).rss _ _)
      apply SeparateAt.prod (s.wire (rows (some j) i))
      exact ((word _).triple.prod (client.option rfl)) _ _

end LeafSeparation
end Shark.Protocol
