import Shark.Nand

/-! Lowering typed circuits to Boolean circuits.

Each endpoint specifies which individual bits constitute a value. Pairs are
concatenations and a fixed lookup is a projection. Even for a type with
infinitely many potential indices, any particular execution of the compiler
works with a *finite* vector of live Boolean wires. The representation of
a constant uses constant pins. No type equality decision procedure or
uniformity of circuit construction is required.

The basis below contains only operations with certified NAND cost. Its
contract is local to one operation, with no reference to the privacy games.
The compiler proves the size bound by induction on the full typed circuit.
-/
namespace Shark.Nand
open Circuits

namespace BitLayout
variable (L : BitLayout) {X A B : Type}

/-- A local endpoint supplies the shape. These three laws are now definitional
    equalities for the displayed shapes, not assumptions on a global choice. -/
abbrev reads {A : Type} [Shape A] (p : A → Bool) := Shape.reads L p

theorem boolean (p : Bool → Bool) : L.reads p ↔ p = id := Iff.rfl

variable [Shape A] [Shape B]

theorem product (p : A × B → Bool) : L.reads p ↔
    (∃ q : A → Bool, L.reads q ∧ p = fun a => q a.1) ∨
    (∃ q : B → Bool, L.reads q ∧ p = fun a => q a.2) := Iff.rfl

theorem array {I : Type} (p : (I → B) → Bool) : L.reads p ↔
    ∃ (i : I) (q : B → Bool), L.reads q ∧ p = fun a => q (a i) := Iff.rfl

/-- There is a concrete configuration at *all* public dimensions, even
    when the interval is empty. Only indices in small domains are one-hot.
    Large fields use binary digits. -/
def interval (n m : Nat) : BitLayout := ⟨m, n + m⟩

theorem index_bits (n m : Nat) (p : Fin n → Bool) :
    (interval n m).reads p ↔ ∃ j, p = fun x => decide (x = j) := by
  change (if n ≤ n + m then _ else _) ↔ _
  simp only [Nat.le_add_right, ↓reduceIte]

theorem disclosure_bits (n m : Nat) (p : Option (Fin n) → Bool) :
    (interval n m).reads p ↔ ∃ j, p = fun x => decide (x = some j) := by
  change ((decide (n + m < n) = true ∧ p = Option.isSome) ∨
    ∃ q : Fin n → Bool, (interval n m).reads q ∧ p = fun x => x.elim false q) ↔ _
  constructor
  · rintro (⟨absent,_⟩ | ⟨q,hq,rfl⟩)
    · exact False.elim ((Nat.not_lt_of_ge (Nat.le_add_right n m)) (of_decide_eq_true absent))
    · obtain ⟨j,rfl⟩ := (index_bits n m q).mp hq
      exact ⟨j, by funext x; cases x <;> simp⟩
  · rintro ⟨j,rfl⟩
    exact Or.inr ⟨_, (index_bits n m _).mpr ⟨j,rfl⟩, by funext x; cases x <;> simp⟩

/-- Every projected bit is physically present as an input wire or constant.
    The pin is fixed across the whole input family X. -/
def Holds (e : X → Bits n) (a : X → A) : Prop :=
  ∀ p : A → Bool, L.reads p → ∃ i : Pin n, ∀ x, i.run (e x) = p (a x)

theorem hold_const (e : X → Bits n) (b : B) : L.Holds e (fun _ => b) :=
  fun p _ => ⟨.fixed (p b), fun _ => rfl⟩

theorem hold_pair {e : X → Bits n} {a : X → A} {b : X → B}
    (ha : L.Holds e a) (hb : L.Holds e b) : L.Holds e (fun x => (a x, b x)) := by
  intro p hp
  rcases (L.product p).mp hp with ⟨q,h,rfl⟩ | ⟨q,h,rfl⟩
  · exact ha q h
  · exact hb q h

theorem hold_left {e : X → Bits n} {a : X → A} (h : L.Holds e a) (f : X → Bits m) :
    L.Holds (fun x => append (e x) (f x)) a := by
  intro p hp
  obtain ⟨i,hi⟩ := h p hp
  refine ⟨i.rewire (fun j => .input (j.castAdd m)), fun x => ?_⟩
  simp [hi]

theorem hold_right {f : X → Bits m} {a : X → A} (h : L.Holds f a) (e : X → Bits n) :
    L.Holds (fun x => append (e x) (f x)) a := by
  intro p hp
  obtain ⟨i,hi⟩ := h p hp
  refine ⟨i.rewire (fun j => .input (j.natAdd n)), fun x => ?_⟩
  simp [hi]

theorem hold_app {I : Type} {e : X → Bits n} {a : X → I → A} (h : L.Holds e a) (i : I) :
    L.Holds e (fun x => a x i) :=
  fun p hp => h (fun f => p (f i)) ((L.array _).mpr ⟨i, p, hp, rfl⟩)

/-- An output whose bits are available can be emitted with just wiring. -/
theorem emit {e : X → Bits n} {a : X → A} (h : L.Holds e a)
    (enc : A → Bits m) (access : ∀ i, L.reads (fun x => enc x i)) :
    ∃ pins : Fin m → Pin n, ∀ x, (Net.output pins).run (e x) = enc (a x) := by
  have bits i := h _ (access i)
  exact ⟨fun i => Classical.choose (bits i),
    fun x => funext fun i => Classical.choose_spec (bits i) x⟩

/-- Local gate implementation contract. Given wires for a, compute wires
    for f(a) at the stated NAND cost, simultaneously for all possible inputs.
    The witness can exploit known constants and repeated pins. -/
def Implements (f : A → B) (bound : Nat) : Prop :=
  ∀ {X : Type} {n : Nat} (e : X → Bits n) (a : X → A), L.Holds e a →
    ∃ m, ∃ net : Net n m, net.size ≤ bound ∧
      L.Holds (fun x => net.run (e x)) (fun x => f (a x))

/-- A single conventional NAND implementation on fixed bit encodings
    discharges the local contract by reindexing its input pins. -/
theorem implements_of_net {f : A → B} {i o : Nat} (input : A → Bits i)
    (access : ∀ j, L.reads (fun x => input x j)) (net : Net i o)
    (out : L.Holds (fun x => net.run (input x)) f) : L.Implements f net.size := by
  intro X n e a h
  obtain ⟨pins, hp⟩ := L.emit h input access
  refine ⟨o, (Net.output pins).comp net, by simp, ?_⟩
  intro p hread
  obtain ⟨j,hj⟩ := out p hread
  refine ⟨j, fun x => ?_⟩
  simp only [Net.run_comp, hp]
  exact hj (a x)

/-- A basis of positively priced Boolean implementations. -/
def basis : Basis where
  Gate A B _ _ := {g : (A → B) × Nat // 1 ≤ g.2 ∧ L.Implements g.1 g.2}
  eval g := g.val.1
  cost g := g.val.2

theorem positive (g : L.basis.Gate A B) : 1 ≤ L.basis.cost g := g.property.1

theorem has_iff (f : A → B) (s : Nat) :
    L.basis.Has f s ↔ 1 ≤ s ∧ L.Implements f s := by
  constructor
  · rintro ⟨g,rfl,h⟩
    refine ⟨Nat.le_trans (L.positive g) h, ?_⟩
    intro X n e a ha
    obtain ⟨m,d,c,out⟩ := g.property.2 e a ha
    exact ⟨m,d,Nat.le_trans c h,out⟩
  · intro h
    exact ⟨⟨(f,s), h⟩, rfl, Nat.le_refl _⟩

private theorem bundle {I : Type} (e : X → Bits n) (z : I → X → A) (s : I → Nat)
    (build : ∀ i, ∃ k, ∃ d : Net n k, d.size ≤ s i ∧ L.Holds (fun x => d.run (e x)) (z i))
    (is : List I) :
    ∃ k, ∃ d : Net n k, d.size ≤ (is.map s).sum ∧
      ∀ i ∈ is, L.Holds (fun x => d.run (e x)) (z i) := by
  induction is with
  | nil => exact ⟨0, .output Fin.elim0, Nat.le_refl 0, by simp⟩
  | cons i is ih =>
    obtain ⟨k,d,cd,hd⟩ := build i
    obtain ⟨m,g,cg,hg⟩ := ih
    refine ⟨k+m, d.parallel g, by simpa using Nat.add_le_add cd cg, ?_⟩
    simp only [Net.run_parallel]
    intro j hj
    rcases List.mem_cons.mp hj with rfl | ht
    · exact L.hold_left hd _
    · exact L.hold_right (hg j ht) _

/-- The structural compiler. Every basis gate contributes its certified
    cost once, including each entry in a bundle. -/
theorem lower (C : Circuit L.basis A B) : L.Implements C.eval C.size := by
  induction C with
  | id => exact fun e a h => ⟨_, .output Pin.input, Nat.le_refl 0, h⟩
  | const b => exact fun e a _ => ⟨0, .output Fin.elim0, Nat.le_refl 0, L.hold_const _ b⟩
  | gate g => exact g.property.2
  | comp F G ih ig =>
    intro X n e a h
    obtain ⟨k,d,cd,hd⟩ := ih e a h
    obtain ⟨m,g,cg,hg⟩ := ig _ _ hd
    refine ⟨m, d.comp g, ?_, ?_⟩
    · rw [Net.size_comp]; exact Nat.add_le_add cd cg
    · simp only [Net.run_comp]; exact hg
  | pair F G ih ig =>
    intro X n e a h
    obtain ⟨k,d,cd,hd⟩ := ih e a h
    obtain ⟨m,g,cg,hg⟩ := ig e a h
    refine ⟨k+m, d.parallel g, ?_, ?_⟩
    · rw [Net.size_parallel]; exact Nat.add_le_add cd cg
    · simp only [Net.run_parallel]
      exact L.hold_pair (L.hold_left hd _) (L.hold_right hg _)
  | fst =>
    intro X n e a h
    refine ⟨_, .output Pin.input, Nat.le_refl 0, ?_⟩
    exact fun p hp => h (fun v => p v.1) ((L.product _).mpr (.inl ⟨_, hp, rfl⟩))
  | snd =>
    intro X n e a h
    refine ⟨_, .output Pin.input, Nat.le_refl 0, ?_⟩
    exact fun p hp => h (fun v => p v.2) ((L.product _).mpr (.inr ⟨_, hp, rfl⟩))
  | app i =>
    intro X n e a h
    exact ⟨_, .output Pin.input, Nat.le_refl 0, L.hold_app h i⟩
  | @pi A B _ _ n F ih =>
    intro X k e a h
    obtain ⟨m,d,cd,hd⟩ := L.bundle e (fun i x => (F i).eval (a x)) (fun i => (F i).size)
      (fun i => ih i e a h) (List.finRange n)
    refine ⟨m, d, cd, ?_⟩
    intro p hp
    obtain ⟨i,q,hq,rfl⟩ := (L.array p).mp hp
    exact hd i (List.mem_finRange _) q hq

/-- On a concrete input encoding, obtain an actual Boolean net computing
    all the requested output bits simultaneously. -/
theorem compile {i o s : Nat} {f : A → B} (h : Computable L.basis s f)
    {e : X → Bits i} {a : X → A} (input : L.Holds e a)
    (out : B → Bits o) (read : ∀ j, L.reads (fun b => out b j)) :
    ∃ d : Net i o, d.size ≤ s ∧ ∀ x, d.run (e x) = out (f (a x)) := by
  obtain ⟨C,rfl,cost⟩ := h
  obtain ⟨k,d,cd,hout⟩ := L.lower C e a input
  obtain ⟨pins,hp⟩ := L.emit hout out read
  refine ⟨d.comp (.output pins), ?_, fun x => ?_⟩
  · simp only [Net.size_comp, Net.size, Nat.add_zero]; exact Nat.le_trans cd cost
  · rw [Net.run_comp]; exact hp x

/-- An output serialization made of visible fields is a wiring operation.
    We charge one typed gate, including when all bits are projections. -/
theorem serializer {m : Nat} (enc : A → Bits m)
    (read : ∀ j, L.reads (fun a => enc a j)) : Computable L.basis 1 enc := by
  have h : L.basis.Has enc 1 := by
    refine (L.has_iff _ _).mpr ⟨Nat.le_refl _, ?_⟩
    intro Y k e a ha
    refine ⟨k, .output Pin.input, Nat.zero_le _, ?_⟩
    intro p hp
    obtain ⟨i, q, hq, rfl⟩ := (L.array p).mp hp
    rw [(L.boolean q).mp hq]
    exact ha _ (read i)
  obtain ⟨g,hg,cg⟩ := h
  exact ⟨.gate g,hg,cg⟩

end BitLayout

end Shark.Nand
