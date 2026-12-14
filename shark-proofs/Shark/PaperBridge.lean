import Shark.PaperPrivacy
import Shark.EqualLeakage

/-! Transfer from the checked packed-epoch experiment to Appendix A.
    A deployment supplies the execution/encoding correspondence and the
    efficient programs for the paper's full views. -/
namespace Shark.PaperBridge
open EndToEnd
open PaperPrivacy (Setting Requests Programs acceptance Secure)
open SecurityTheorem (Role)
open PrimitiveCalls (Law)

variable (cfg : Nat → Parameters) (role : Role)
    (C : ∀ l, Fin (cfg l).m → Bool)

/-- Pack the public control word and every additional word into each
    block using the same serialization as the modeled reply. -/
def setting : Setting where
  blocks l := (cfg l).n
  slots l := (cfg l).m
  width l := Width (cfg l)
  database l i := pack (cfg l) ((cfg l).store.database i) (fun j => (cfg l).words j i)
  role := shareRole role
  corrupt := C

/-- Fix one entire test and both protocol/observer coin laws per observer,
    independently of the history. Collision behavior may depend on the actual
    history. Only that behavior, the requests and the public coalition are
    set when forming a trial. -/
structure Adapter where
  skeleton : ∀ l, Trial (cfg l) role
  failure : ∀ l, Trace (cfg l).n (cfg l).m → Key (cfg l) role → Raw (cfg l) role →
    ConcreteSecurity.Failure (cfg l).m (cfg l).k (cfg l).p (Width (cfg l)) (View (cfg l) role)

def Adapter.trial (a : Adapter cfg role) (l : Nat) (q : Trace (cfg l).n (cfg l).m) : Trial (cfg l) role :=
  {a.skeleton l with query := q, corrupt := C l, failure := a.failure l q}

variable (inst : ∀ l, Instantiation (cfg l) role) (base : Nat → Circuits.Basis)
    {FullView : Nat → Type} (P : Programs (setting cfg role C) FullView)
    (actual : ∀ l, Requests (setting cfg role C) l → Law (FullView l))

/-- Representation of one full-view observer by a fixed model observer for
    actual executions. The equality on probabilities is pointwise in the
    requests. All auxiliary payloads and random coins must be accounted for. -/
structure Represents (D : P.Observer) (a : Adapter cfg role) : Prop where
  efficient : Efficient cfg role base a.skeleton
  failureCost : ∀ q : ∀ l, Trace (cfg l).n (cfg l).m,
    BadRunCost cfg role base inst (fun l => a.trial cfg role C l (q l))
  wellFormed : ∀ l q, WellFormed (cfg l) role (inst l) (a.trial cfg role C l q)
  actual_eq : ∀ l q, acceptance (actual l q) (P.runObserver D l) =
    realProbability (cfg l) role (inst l) (a.trial cfg role C l q)

/-- Lift packed-epoch privacy using an efficient full-view sampler that
    executes the honest protocol on the canonical completion. Representation
    involves only actual runs. The same observer adapter is used across all
    traces, and sampler correctness is required only for feasible disclosures. -/
theorem secure_of_epoch (epoch : EpochPrivacy cfg role inst base)
    (cover : ∀ D, P.observerPPT D → ∃ a, Represents cfg role C inst base P actual D a)
    (legal : ∀ l, 0 < (cfg l).m → 0 < (cfg l).n)
    (S : P.Simulator) (ppt : P.simulatorPPT S)
    (samples : ∀ l (q : Trace (cfg l).n (cfg l).m) (f : FullView l → Rat),
      let leak := disclose (C l) q
      (P.runSimulator S l leak).mean f =
        (actual l (PaperPrivacy.complete (setting cfg role C) legal l leak)).mean f) :
    Secure (setting cfg role C) P actual := by
  apply PaperPrivacy.secure_of_completion _ P actual legal _ S ppt samples
  intro q q' same D hD
  obtain ⟨a, ha⟩ := cover D hD
  let t l := a.trial cfg role C l (q l)
  have bounded := epoch.same_disclosure_with_failure t q' (fun l => a.failure l (q' l))
    ha.efficient (ha.failureCost q) (ha.failureCost q')
    (fun l => ha.wellFormed l (q l)) (fun l => ha.wellFormed l (q' l)) same
  simp only [ha.actual_eq]
  exact bounded

end Shark.PaperBridge
