import Shark.Epoch

/-! A conditional composition result for fixed archive request traces in the
ideal block-store hybrid. The paper's templates specify batch counts. The
pacing, bootstrap behavior and other visible traffic below are additional
hypotheses on the archive client and network model. -/

namespace Shark.Archive

structure PageLeak where
  startTime : Nat
  template : Nat

structure Store where
  blocks : Nat
  perEpoch : Nat
  epochs : Nat
  indexWidth : Nat
  blockWidth : Nat
  encode : Fin blocks → BitVec indexWidth
  db : Fin blocks → BitVec blockWidth

variable {stores : Nat}

/-- Distinguish bootstrap metadata accesses from the numbered template rounds. -/
inductive Phase where
  | bootstrap
  | round (number : Nat)

structure SlotStamp where
  phase : Phase
  issueTime : Nat
  finishTime : Nat

/-- Ordered observable traffic metadata, including setup, retries, padding,
and any incidental messages. Endpoints name the two communicating parties. -/
structure WireEvent where
  time : Nat
  sender : Nat
  recipient : Nat
  bytes : Nat

structure Schedule (cfg : Fin stores → Store) where
  slots : (s : Fin stores) → Fin (cfg s).epochs → Fin (cfg s).perEpoch → SlotStamp
  wire : List WireEvent

abbrev Plan (cfg : Fin stores → Store) :=
  (s : Fin stores) → Fin (cfg s).epochs → Trace (cfg s).blocks (cfg s).perEpoch

abbrev Tapes (cfg : Fin stores → Store) :=
  (s : Fin stores) → Fin (cfg s).epochs →
    EpochTape (cfg s).blocks (cfg s).perEpoch (cfg s).indexWidth (cfg s).blockWidth

abbrev Before (cfg : Fin stores → Store) :=
  (s : Fin stores) → Fin (cfg s).epochs →
    Provisional (cfg s).blocks (cfg s).perEpoch (cfg s).indexWidth (cfg s).blockWidth

abbrev Coalition (cfg : Fin stores → Store) :=
  (s : Fin stores) → Fin (cfg s).epochs → Fin (cfg s).perEpoch → Bool

abbrev ClientLeak (cfg : Fin stores → Store) :=
  (s : Fin stores) → Fin (cfg s).epochs → Leakage (cfg s).blocks (cfg s).perEpoch

structure View (cfg : Fin stores → Store) where
  schedule : Schedule cfg
  storeViews : (s : Fin stores) → Fin (cfg s).epochs →
    EpochView (cfg s).blocks (cfg s).perEpoch (cfg s).indexWidth (cfg s).blockWidth

def realBrowse {cfg : Fin stores → Store} (role : ShareRole) (schedule : Schedule cfg)
    (before : Before cfg) (corrupt : Coalition cfg) (q : Plan cfg) (t : Tapes cfg) : View cfg :=
  ⟨schedule, fun s e => realEpoch (cfg s).encode (cfg s).db role
    (before s e) (corrupt s e) (q s e) (t s e)⟩

def simulateBrowse {cfg : Fin stores → Store} (role : ShareRole) (schedule : Schedule cfg)
    (leak : ClientLeak cfg) (t : Tapes cfg) : View cfg :=
  ⟨schedule, fun s e => simulateEpoch (cfg s).encode (cfg s).db role (leak s e) (t s e)⟩

/-- One static provider observes all stores. The joint tape has independent
store/epoch coordinates. Public store shapes fix the number of padded slots.
The schedule equality includes *all* visible wire events, including the
pre-template prefix. Corrupt/background requests may be interleaved when
their disclosed indices are fixed given the public input. -/
theorem paced_browse_private_with_background {Page : Type} (role : ShareRole)
    (leak : Page → PageLeak) (cfg : PageLeak → Fin stores → Store)
    (publicSchedule : ∀ l, Schedule (cfg l)) (observed : ∀ p, Schedule (cfg (leak p)))
    (paced : ∀ p, observed p = publicSchedule (leak p))
    (before : ∀ p, Before (cfg (leak p))) (q : ∀ p, Plan (cfg (leak p)))
    (corrupt : ∀ p, Coalition (cfg (leak p))) (background : ∀ l, ClientLeak (cfg l))
    (known : ∀ p s e, disclose (corrupt p s e) (q p s e) = background (leak p) s e) :
    ∃ sim : ∀ l, Tapes (cfg l) → View (cfg l), ∀ p,
      UniformEquivalent (realBrowse role (observed p) (before p) (corrupt p) (q p))
        (sim (leak p)) := by
  refine ⟨fun l => simulateBrowse role (publicSchedule l) (background l), fun p => ?_⟩
  refine ⟨Iso.pi (fun s => Iso.pi (fun e => epochCoupling
    ((cfg (leak p)) s).encode ((cfg (leak p)) s).db role
    (before p s e) (corrupt p s e) (q p s e))), ?_⟩
  intro t
  simp only [simulateBrowse, realBrowse, View.mk.injEq]
  constructor
  · exact (paced p).symm
  · funext s e
    rw [← known p s e]
    apply epoch_agrees

/-- For an honest page-load trace (including its dummy requests), the only
page-dependent input to one simulator is the start time and template. This
is a statement about the wrapper with the given pacing hypothesis; it does
not implement a browser or establish that an actual browser satisfies it. -/
theorem paced_browse_private {Page : Type} (role : ShareRole)
    (leak : Page → PageLeak) (cfg : PageLeak → Fin stores → Store)
    (publicSchedule : ∀ l, Schedule (cfg l)) (observed : ∀ p, Schedule (cfg (leak p)))
    (paced : ∀ p, observed p = publicSchedule (leak p))
    (before : ∀ p, Before (cfg (leak p))) (q : ∀ p, Plan (cfg (leak p))) :
    ∃ sim : ∀ l, Tapes (cfg l) → View (cfg l), ∀ p,
      UniformEquivalent (realBrowse role (observed p) (before p) (fun _ _ _ => false) (q p))
        (sim (leak p)) :=
  paced_browse_private_with_background role leak cfg publicSchedule observed paced before q
    (fun _ _ _ _ => false) (fun _ _ _ _ => none) (fun _ _ _ => rfl)

end Shark.Archive
