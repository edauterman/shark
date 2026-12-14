import Shark.BitCompiler
import Shark.CircuitSecurity

/-! Primitive security on encoded challenges against nonuniform Boolean
    circuits. The game hypotheses quantify only over NAND networks and
    their actual sizes. Compilation transfers these hypotheses to the
    intermediate typed circuits used by the reductions. -/
namespace Shark.Nand
open Circuits
open EndToEnd (HardAtPolynomialSize)

/-- A faithful polynomial-width representation of an entire primitive
    challenge. An observer receives all its bits, in the same format in
    either branch of the challenge. -/
structure Code (A : Nat → Type) where
  width : Nat → Nat
  poly : Polynomial width
  encode : ∀ l, A l → Bits (width l)
  inj : ∀ l, Function.Injective (encode l)

/-- A typed predicate on this challenge can be simulated on its encoding
    using no more NAND gates than its charged size. -/
def Compiles {A : Nat → Type} [∀ l, Shape (A l)] (B : Nat → Basis) (e : Code A) : Prop :=
  ∀ l (C : Circuit (B l) (A l) Bool), ∃ d : Net (e.width l) 1,
    d.size ≤ C.size ∧ ∀ a, d.run (e.encode l a) 0 = C.eval a

section Expansion
variable {K A : Nat → Type}

/-- A seed expansion versus a uniform stream, or a keyed table versus
    a uniform table. The keyed and uniform branches use the same encoding.
    For every polynomial NAND size bound, one negligible bound covers all
    tests of that size at every security parameter. -/
def ExpansionHard (keys : ∀ l, NonemptyEnumeration (K l))
    (tables : ∀ l, NonemptyEnumeration (A l)) (F : ∀ l, K l → A l) (e : Code A) : Prop :=
  HardAtPolynomialSize fun l s eps =>
    ∀ d : Net (e.width l) 1, d.size ≤ s →
      (prob (keys l) (fun k => d.run (e.encode l (F l k)) 0) -
        prob (tables l) (fun a => d.run (e.encode l a) 0)).abs ≤ eps

variable [∀ l, Shape (A l)] {keys : ∀ l, NonemptyEnumeration (K l)} {tables : ∀ l, NonemptyEnumeration (A l)}
    {F : ∀ l, K l → A l} {e : Code A} {B : Nat → Basis}

theorem ExpansionHard.prg (h : ExpansionHard keys tables F e) (compile : Compiles B e) :
    HardAtPolynomialSize (fun l => PRGHard (keys l) (tables l) (F l) (B l)) := by
  intro s poly
  obtain ⟨eps, small, hard⟩ := h s poly
  refine ⟨eps, small, fun l C size => ?_⟩
  obtain ⟨d, cost, agrees⟩ := compile l C
  simpa only [agrees] using hard l d (Nat.le_trans cost size)

theorem ExpansionHard.prf (h : ExpansionHard keys tables F e) (compile : Compiles B e) :
    HardAtPolynomialSize (fun l => PRFHard (keys l) (tables l) (F l) (B l)) :=
  h.prg compile

end Expansion

section Points
variable {X Y : Nat → Type} [∀ l, DecidableEq (X l)] [∀ l, Add (Y l)]
    [∀ l, OfNat (Y l) 0] [∀ l, OfNat (Y l) 1]

/-- Single-key DPF privacy. One bound holds simultaneously for either
    evaluator, all pairs of points and all tests of the given size. -/
def PointHard (S : ∀ l, StashDPF.Scheme (X l) (Y l))
    (gen : ∀ l, NonemptyEnumeration (S l).Coins) (e : Code (fun l => (S l).Key)) : Prop :=
  HardAtPolynomialSize fun l s eps =>
    ∀ (side : StashDPF.Side) (a b : X l) (d : Net (e.width l) 1), d.size ≤ s →
      (prob (gen l) (fun c =>
        d.run (e.encode l (StashDPF.selectKey side ((S l).gen a c))) 0) -
       prob (gen l) (fun c =>
        d.run (e.encode l (StashDPF.selectKey side ((S l).gen b c))) 0)).abs ≤ eps

theorem PointHard.dpf {S : ∀ l, StashDPF.Scheme (X l) (Y l)}
    {gen : ∀ l, NonemptyEnumeration (S l).Coins} {e : Code (fun l => (S l).Key)}
    {B : Nat → Basis} (h : PointHard S gen e) (compile : Compiles B e) :
    HardAtPolynomialSize (fun l s eps => ∀ side, DPFHard (S l) side (gen l) (B l) s eps) := by
  intro s poly
  obtain ⟨eps, small, hard⟩ := h s poly
  refine ⟨eps, small, fun l side a b C size => ?_⟩
  obtain ⟨d, cost, agrees⟩ := compile l C
  simpa only [agrees] using hard l side a b d (Nat.le_trans cost size)

end Points
/-- Every wire used to represent a primitive challenge must be a pin
    of the bit string provided in that game. -/
structure InputCode (L : Nat → BitLayout) (A : Nat → Type) [∀ l, Shape (A l)] extends Code A where
  pins : ∀ l, (L l).Holds (encode l) id

theorem InputCode.compiles {L : Nat → BitLayout} {A : Nat → Type} [∀ l, Shape (A l)] (e : InputCode L A) :
    Compiles (fun l => (L l).basis) e.toCode := by
  intro l C
  obtain ⟨d,h,hd⟩ := (L l).compile (f := C.eval) (s := C.size)
    ⟨C,rfl,Nat.le_refl _⟩ (e.pins l) (fun b _ => b : Bool → Bits 1)
    (fun _ => ((L l).boolean id).mpr rfl)
  exact ⟨d,h,fun x => congrFun (hd x) 0⟩


/-- Regression for the former zero-cost truth-table issue. On an encoded
    challenge, a zero-cost typed test is exactly one pin (possibly constant).
    This statement requires no restriction on the circuit's intermediate types. -/
theorem InputCode.zero_test {L : Nat → BitLayout} {A : Nat → Type} [∀ l, Shape (A l)] (e : InputCode L A)
    (l : Nat) (f : A l → Bool) (h : Computable (L l).basis 0 f) :
    ∃ pin : Pin (e.width l), ∀ a, pin.run (e.encode l a) = f a := by
  obtain ⟨C, rfl, hc⟩ := h
  obtain ⟨d, cd, hd⟩ := e.compiles l C
  have bound : d.size ≤ 0 := Nat.le_trans cd hc
  cases d with
  | output pins => exact ⟨pins 0, hd⟩
  | nand i j rest =>
    simp only [Net.size] at bound
    omega

end Shark.Nand
