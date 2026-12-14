import Shark.Observed
import Shark.GoodRun

/-! The model's epoch run as a circuit in the hidden stream, for each role.
    The keys, the request sequence and every other coin are fixed. These are
    the three long derivations behind `stream_run`; they are kept in their own
    file so that the statements built on them rebuild quickly. -/
namespace Shark.EndToEnd
open Circuits Games
open SecurityTheorem (Role)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 64000000 in
theorem stream_data_first : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (q : Trace x.n x.m) (C : Fin x.m → Bool)
    (u : Raw x (.data .first)) (k : Key x (.data .first)),
    PComp base v R (fun z : StreamSpace x (.data .first) =>
      goodCore x (.data .first) () q C k
        (pinned x (.data .first) ((opposite x (.data .first)).put u z))) := by
  apply Exists.intro
  intro x base v g q C u k
  use_gates g
  simp only [goodCore, pinned]
  comp

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 64000000 in
theorem stream_data_second : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (q : Trace x.n x.m) (C : Fin x.m → Bool)
    (u : Raw x (.data .second)) (k : Key x (.data .second)),
    PComp base v R (fun z : StreamSpace x (.data .second) =>
      goodCore x (.data .second) () q C k
        (pinned x (.data .second) ((opposite x (.data .second)).put u z))) := by
  apply Exists.intro
  intro x base v g q C u k
  use_gates g
  simp only [goodCore, pinned]
  comp

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 64000000 in
theorem stream_dealer : ∃ R : Poly, ∀ (x : Parameters) (base : Basis) (v : Nat → Nat)
    (_ : Gates base v x) (splits : SplitInput x .dealer) (q : Trace x.n x.m) (C : Fin x.m → Bool)
    (u : Raw x .dealer) (k : Key x .dealer),
    PComp base v R (fun z : StreamSpace x .dealer =>
      goodCore x .dealer splits q C k (pinned x .dealer ((opposite x .dealer).put u z))) := by
  apply Exists.intro
  intro x base v g splits q C u k
  use_gates g
  simp only [goodCore, pinned]
  comp

end Shark.EndToEnd
