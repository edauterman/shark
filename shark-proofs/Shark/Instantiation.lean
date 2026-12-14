import Shark.TapeCodes

/-! # Building an implementation from local circuit assumptions

This constructor checks that the representations, the catalogue, and the
simulator input requirements fit together. It derives all seven challenge
codes and both simulator codes. No hardness or protocol security hypothesis
is involved. -/
namespace Shark.Protocol
open Circuits Nand

/-- A polynomial-size deterministic decoder from a binary rank. All
    field bits must appear at fixed pins. Equal input and output lengths
    allow padding. The order can be chosen to suit the decoder. -/
structure TapeCircuit (L : Nat → BitLayout) {R : Nat → Type} [∀ l, Shape (R l)]
    (e : ∀ l, NonemptyEnumeration (R l)) where
  order : ∀ l, Iso (R l) (Fin (e l).tapes.length)
  width : Nat → Nat
  poly : Polynomial width
  net : ∀ l, Net (width l) (width l)
  cost : Polynomial fun l => (net l).size
  outputs : ∀ l, (L l).Holds
    (fun x => (net l).run (Binary.digits (width l) ((order l).toFun x).val)) id

/-- Bit separation proves that the outputs are automatically injective on
    ranks of valid tapes. No separate decoding or cardinality law is needed. -/
def TapeCircuit.source {L : Nat → BitLayout} {R : Nat → Type} [∀ l, Shape (R l)]
    {e : ∀ l, NonemptyEnumeration (R l)} (t : TapeCircuit L e) (s : Compact L R) :
    RandomSource L e where
  code := {
    width := t.width
    poly := t.poly
    encode := fun l x => (t.net l).run (Binary.digits (t.width l) ((t.order l).toFun x).val)
    pins := t.outputs
    inj := by
      intro l x y equal
      apply s.sep l
      intro g hg
      obtain ⟨pin, h⟩ := t.outputs l g hg
      exact (h x).symm.trans ((congrArg pin.run equal).trans (h y)) }
  order := t.order
  unrank := t.net
  cost := t.cost
  correct := fun _ _ => rfl

/-- A sufficient set of inputs for the implementation premise in
    `block_store_security`. The resulting representation of the primitive
    challenges is the nonuniform ordering from `Challenges.ofCompact`.
    Hardness must be checked for those challenges separately. -/
noncomputable def Implementation.ofLocal {M : Nat → Model} (a : Instance M)
    (e : LeafCodes M) (v : Nat → Nat → Nat) (poly : ∀ i, Polynomial (fun l => v l i))
    (ops : ∀ l, Operations (M l) (v l))
    (pw : Polynomial (fun l => (M l).w)) (pk : Polynomial (fun l => (M l).k))
    (tags : ∃ w, Polynomial w ∧ ∀ l, (M l).p + 1 ≤ 2 ^ w l)
    (data : TapeCircuit (wireLayout M) (fun l => dataSimEnum (a.sp l) (a.data l)))
    (dealer : TapeCircuit (wireLayout M) (fun l => dealerSimEnum (a.sp l) (a.dealer l))) :
    Implementation a := by
  have pn := polynomial_le (poly 2) (fun l => (ops l).dimN)
  have pm := polynomial_le (poly 1) (fun l => (ops l).dimM)
  have pd := polynomial_le (poly 3) (fun l => (ops l).dimD)
  have tapes := e.simTapes pn pm pd pk pw tags
  exact ⟨Challenges.ofCompact (M := M) pn pm pd pw tags e.labels e.tagKey e.wordKey,
    e, v, poly, ops, pw, pk, tags, data.source tapes.1, dealer.source tapes.2⟩

end Shark.Protocol
