import Shark.StreamCore

/-! The seed-expansion (PRG) reduction's cost. With the keys and every other
    coin fixed, the reduction runs the model's epoch on the candidate stream,
    replays the wire simulators and applies the trial's test. The run is a
    circuit of one fixed polynomial size on every key. On keys with a label
    collision the modeled view is the trial's failure handler, whose cost
    belongs to the trial unless the trial keeps running the model. -/
namespace Shark.EndToEnd
open Circuits Games
open SecurityTheorem (Role)

/-- The model's run on any keys, as a function of the hidden stream, is a
    circuit of one fixed polynomial size. -/
theorem stream_run : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (r : Role) (splits : SplitInput x r) (q : Trace x.n x.m)
    (C : Fin x.m → Bool) (u : Raw x r) (k : Key x r),
    PComp base v R (fun z : StreamSpace x r =>
      goodCore x r splits q C k (pinned x r ((opposite x r).put u z))) := by
  obtain ⟨R1, h1⟩ := stream_data_first
  obtain ⟨R2, h2⟩ := stream_data_second
  obtain ⟨R3, h3⟩ := stream_dealer
  refine ⟨R1.add (R2.add R3), fun x base v g r splits q C u k => ?_⟩
  cases r with
  | data s =>
    cases s
    · exact (h1 x base v g q C u k).le (by simp only [Poly.eval]; omega)
    · exact (h2 x base v g q C u k).le (by simp only [Poly.eval]; omega)
  | dealer => exact (h3 x base v g splits q C u k).le (by simp only [Poly.eval]; omega)

/-- On keys with a label collision the model replaces the run by the trial's
    failure handler. This bounds the size of that replacement view as a
    function of the hidden stream. It is a condition on the trial. -/
def BadRunSize (x : Parameters) (r : Role) (base : Basis) (e : Instantiation x r)
    (t : Trial x r) (b : Nat) : Prop :=
  ∀ (k : Key x r) (u : Raw x r), keyBad x r k = true →
    Computable base b (fun z : StreamSpace x r => rawCore x r e t k ((opposite x r).put u z))

/-- A trial that keeps running the model on colliding keys meets `BadRunSize`
    with the size of the ordinary run. -/
theorem badRunSize_keepRunning : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (r : Role) (e : Instantiation x r) (t : Trial x r)
    (_ : KeepsRunning x r e t), BadRunSize x r base e t (R.eval v) := by
  obtain ⟨R, h⟩ := stream_run
  refine ⟨R, fun x base v g r e t keep k u _ => ?_⟩
  have run : Computable base (R.eval v) (fun z : StreamSpace x r =>
      goodCore x r e.splits t.query t.corrupt k (pinned x r ((opposite x r).put u z))) :=
    h x base v g r e.splits t.query t.corrupt u k
  simpa only [rawCore_keepRunning keep] using run

/-- The seed-expansion reduction adds a circuit of one fixed polynomial size,
    plus the sizes of the wire replay and of the trial's failure run, around
    the trial's test. -/
theorem stream_overhead : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (r : Role) (e : Instantiation x r) (c : Nat) (_ : Replays x r base e c)
    (t : Trial x r) (b : Nat) (_ : BadRunSize x r base e t b) (u : Raw x r × t.Aux)
    (k : Key x r) (cs : List x.Coin),
    Wraps x r base t (R.eval v + c + b) (prgSlice x r e t u k cs) := by
  obtain ⟨R1, h1⟩ := stream_run
  refine ⟨R1, fun x base v g r e c rep t b bad u k cs => ?_⟩
  have ho := rep cs
  cases hk : keyBad x r k
  · have run : PComp base v R1 (fun z : StreamSpace x r =>
        rawCore x r e t k ((opposite x r).put u.1 z)) := by
      have run := h1 x base v g r e.splits t.query t.corrupt u.1 k
      simpa only [fun w => rawCore_good e t k w hk] using run
    exact (Wraps.of_view u.2 run ho (fun _ => rfl)).mono (by omega)
  · exact (Wraps.of_view u.2 (bad k u.1 hk) ho (fun _ => rfl)).mono (by omega)

end Shark.EndToEnd
