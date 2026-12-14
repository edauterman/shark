import Shark.EpochBound

/-! The distributional specification of Appendix A's privacy claim.
    This file is independent of the choice of real protocol sampler, message
    representation and model of efficient algorithms. -/
namespace Shark.PaperPrivacy
open PrimitiveCalls (Law)
open EpochBound (NegligibleRate)

/-- Fix the public database, compromised provider and coalition before
    choosing the simulator. Dimensions and public data may vary with λ. -/
structure Setting where
  blocks : Nat → Nat
  slots : Nat → Nat
  width : Nat → Nat
  database : ∀ l, Fin (blocks l) → BitVec (width l)
  role : ShareRole
  corrupt : ∀ l, Fin (slots l) → Bool

abbrev Requests (c : Setting) (l : Nat) := Trace (c.blocks l) (c.slots l)
abbrev Disclosed (c : Setting) (l : Nat) := Leakage (c.blocks l) (c.slots l)

/-- The interpreters give the distributions of the program codes in a
    concrete probabilistic machine model. Instantiate the PPT predicates with
    polynomial running time in that model on the full input/output encodings,
    including coin generation and writing the transcript. Each simulator code
    denotes one algorithm across parameters and disclosures. Programs may use
    the fixed public context. -/
structure Programs (c : Setting) (View : Nat → Type) where
  Simulator : Type
  Observer : Type
  simulatorPPT : Simulator → Prop
  observerPPT : Observer → Prop
  runSimulator : Simulator → (l : Nat) → Disclosed c l → Law (View l)
  runObserver : Observer → (l : Nat) → View l → Law Bool

/-- Draw a transcript first, then run the observer with fresh private coins. -/
def acceptance (views : Law V) (observe : V → Law Bool) : Rat :=
  views.mean fun v => (observe v).mean fun b => if b then 1 else 0

/-- At an instantiation, `View l` must include the provider's input, private
    coins and all sent/received records, together with the corresponding
    complete input/coins/messages/output of every colluding client.
    `actual l q` must be their joint law for Init and all scheduled steps of
    the m Gets in Appendix A. The definition does not assert that any
    particular Lean transcript is this view. -/
def Secure (c : Setting) {View : Nat → Type} (P : Programs c View)
    (actual : ∀ l, Requests c l → Law (View l)) : Prop :=
  ∃ S : P.Simulator, P.simulatorPPT S ∧ ∀ (q : ∀ l, Requests c l) (D : P.Observer), P.observerPPT D →
    NegligibleRate fun l =>
      (acceptance (actual l (q l)) (P.runObserver D l) -
       acceptance (P.runSimulator S l (disclose (c.corrupt l) (q l))) (P.runObserver D l)).abs

/-- Complete a disclosure using the first public block for each hidden slot.
    An epoch with no slots also admits an empty database. -/
def complete (c : Setting) (legal : ∀ l, 0 < c.slots l → 0 < c.blocks l)
    (l : Nat) (leak : Disclosed c l) : Requests c l := fun i =>
  (leak i).getD ⟨0, legal l (Nat.zero_lt_of_lt i.isLt)⟩

theorem disclose_complete (c : Setting) (legal : ∀ l, 0 < c.slots l → 0 < c.blocks l)
    (l : Nat) (q : Requests c l) :
    disclose (c.corrupt l) (complete c legal l (disclose (c.corrupt l) q)) =
      disclose (c.corrupt l) q := by
  funext i
  cases h : c.corrupt l i <;> simp [disclose, complete, h]

/-- A full-view simulator may run the honest protocol on the public completion.
    Its running time and sampling law are explicit obligations. The privacy
    premise compares only two actual executions with identical disclosures.
    Equality of finite expectations permits different orderings of random tapes. -/
theorem secure_of_completion (c : Setting) {View : Nat → Type} (P : Programs c View)
    (actual : ∀ l, Requests c l → Law (View l))
    (legal : ∀ l, 0 < c.slots l → 0 < c.blocks l)
    (sameDisclosure : ∀ (q q' : ∀ l, Requests c l),
      (∀ l, disclose (c.corrupt l) (q l) = disclose (c.corrupt l) (q' l)) →
      ∀ D, P.observerPPT D → NegligibleRate fun l =>
        (acceptance (actual l (q l)) (P.runObserver D l) -
         acceptance (actual l (q' l)) (P.runObserver D l)).abs)
    (S : P.Simulator) (ppt : P.simulatorPPT S)
    (samples : ∀ l (q : Requests c l) (f : View l → Rat),
      let leak := disclose (c.corrupt l) q
      (P.runSimulator S l leak).mean f = (actual l (complete c legal l leak)).mean f) :
    Secure c P actual := by
  refine ⟨S, ppt, fun q D hD => ?_⟩
  let q' l := complete c legal l (disclose (c.corrupt l) (q l))
  have bound := sameDisclosure q q' (fun l => (disclose_complete c legal l (q l)).symm) D hD
  simpa only [acceptance, samples, q'] using (show _ from bound)

end Shark.PaperPrivacy
