import Shark.Security

/-! Conditional reduction for a full wire transcript. The collision-free
endpoint and simulator are the protocol-specific experiments from Epoch. The
other games and their adjacent reductions must be supplied for an instantiation. -/

namespace Shark.Security
open Bounds

variable (cfg : Nat → Config) {Aux Wire : Nat → Type}

/-- Use a common uniform probability space for the ideal endpoint and its
simulator. The auxiliary tape supplies independent coins for the ideal
subprotocol transcripts or independent padding for common denominators. -/
abbrev ReplayTapes (Aux : Nat → Type) (s : Nat) := (cfg s).Tape × Aux s

variable (en : ∀ s, NonemptyEnumeration (ReplayTapes cfg Aux s))

def replaySizes : Sizes :=
  ⟨fun s => (en s).tapes.length, fun s => (en s).positive⟩

def replayGame (make : ∀ s, (cfg s).Tape → (cfg s).View)
    (decode : ∀ s, (cfg s).View → Aux s → Wire s) : Game (replaySizes cfg en) Wire where
  Tape := ReplayTapes cfg Aux
  tapes s := (en s).tapes
  nodup s := (en s).nodup
  complete s := (en s).complete
  length_eq _ := rfl
  sample s tape := decode s (make s tape.1) tape.2

abbrev Run (S : Sizes) (W : Nat → Type) :=
  (∀ s, (cfg s).Coalition) → (∀ s, (cfg s).History) → Game S W

/-- The strongest conditional theorem here. For the actual wire protocol, the
premises require games over the *joint* provider/client view, efficient
distinguishers, and a decoder which reconstructs the ideal-call transcript.
In particular, the MPC premise cannot be discharged by proving DPF key
indistinguishability alone. No premise assumes real/ideal privacy of Get. -/
theorem wire_security_of_hybrids (role : ShareRole) (before : ∀ s, (cfg s).Split)
    (decode : ∀ s, (cfg s).View → Aux s → Wire s) (efficient : Observer Wire → Prop)
    (concrete idealMPC randomTags freshMasks : Run cfg (replaySizes cfg en) Wire)
    (mpc : ∀ C q, ComputationallyIndistinguishable efficient (concrete C q) (idealMPC C q))
    (tags : ∀ C q, ComputationallyIndistinguishable efficient (idealMPC C q) (randomTags C q))
    (masks : ∀ C q, ComputationallyIndistinguishable efficient (randomTags C q) (freshMasks C q))
    (collision : ∀ C q, ComputationallyIndistinguishable efficient (freshMasks C q)
      (replayGame cfg en (fun s => realEpoch (cfg s).encode (cfg s).database role
        (before s) (C s) (q s)) decode)) :
    SimulationPrivate cfg efficient concrete := by
  refine ⟨fun leak => replayGame cfg en (fun s =>
    simulateEpoch (cfg s).encode (cfg s).database role (leak s)) decode, ?_⟩
  intro C q
  apply hybrid_security ⟨concrete C q, idealMPC C q, randomTags C q, freshMasks C q,
    _, _⟩ efficient (mpc C q) (tags C q) (masks C q) (collision C q)
  intro s
  have coupled : UniformEquivalent
      (realEpoch (cfg s).encode (cfg s).database role (before s) (C s) (q s))
      (simulateEpoch (cfg s).encode (cfg s).database role (disclose (C s) (q s))) :=
    ⟨_, epoch_agrees _ _ _ _ _ _⟩
  exact coupled.postprocessCoins (decode s)

end Shark.Security
