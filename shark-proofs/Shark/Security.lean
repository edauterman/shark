import Shark.Bounds
import Shark.Finite
import Shark.Transcript

/-! The simulator-based security statement with an explicit finite probability
space at each security parameter. The enumeration defines the probability
measure; the simulator itself uses the same direct sampling operations as the
ideal protocol. -/

namespace Shark.Security
open Bounds

structure Config where
  blocks : Nat
  slots : Nat
  indexBits : Nat
  blockBits : Nat
  encode : Fin blocks → BitVec indexBits
  encodingInjective : Function.Injective encode
  database : Fin blocks → BitVec blockBits

abbrev Config.Tape (c : Config) := EpochTape c.blocks c.slots c.indexBits c.blockBits
abbrev Config.View (c : Config) := EpochView c.blocks c.slots c.indexBits c.blockBits
abbrev Config.History (c : Config) := Trace c.blocks c.slots
abbrev Config.Disclosure (c : Config) := Leakage c.blocks c.slots
abbrev Config.Coalition (c : Config) := Fin c.slots → Bool
abbrev Config.Split (c : Config) := Provisional c.blocks c.slots c.indexBits c.blockBits

noncomputable def Config.enumeration (c : Config) : NonemptyEnumeration c.Tape :=
  epochEnumeration c.blocks c.slots c.indexBits c.blockBits

noncomputable def sizes (cfg : Nat → Config) : Sizes :=
  ⟨fun s => (cfg s).enumeration.tapes.length, fun s => (cfg s).enumeration.positive⟩

abbrev Experiment (cfg : Nat → Config) := Game (sizes cfg) (fun s => (cfg s).View)

noncomputable def experiment (cfg : Nat → Config)
    (sample : ∀ s, (cfg s).Tape → (cfg s).View) : Experiment cfg where
  Tape s := (cfg s).Tape
  tapes s := (cfg s).enumeration.tapes
  nodup s := (cfg s).enumeration.nodup
  complete s := (cfg s).enumeration.complete
  length_eq _ := rfl
  sample := sample

noncomputable def real (cfg : Nat → Config) (role : ShareRole)
    (before : ∀ s, (cfg s).Split) (C : ∀ s, (cfg s).Coalition)
    (q : ∀ s, (cfg s).History) : Experiment cfg :=
  experiment cfg fun s => realEpoch (cfg s).encode (cfg s).database role (before s) (C s) (q s)

noncomputable def simulator (cfg : Nat → Config) (role : ShareRole)
    (leak : ∀ s, (cfg s).Disclosure) : Experiment cfg :=
  experiment cfg fun s => simulateEpoch (cfg s).encode (cfg s).database role (leak s)

/-- One simulator per public configuration and passive provider, chosen before
the honest indices, the coalition of clients, and the observer. The observer
can use private randomness independent of the protocol. -/
def SimulationPrivate (cfg : Nat → Config) {S : Sizes} {V : Nat → Type}
    (efficient : Observer V → Prop)
    (run : (∀ s, (cfg s).Coalition) → (∀ s, (cfg s).History) → Game S V) : Prop :=
  ∃ sim : (∀ s, (cfg s).Disclosure) → Game S V, ∀ C q,
    ComputationallyIndistinguishable efficient (run C q) (sim fun s => disclose (C s) (q s))

abbrev Private (cfg : Nat → Config) (efficient : Observer (fun s => (cfg s).View) → Prop)
    (run : (∀ s, (cfg s).Coalition) → (∀ s, (cfg s).History) → Experiment cfg) : Prop :=
  SimulationPrivate cfg efficient run

theorem advantage_zero (cfg : Nat → Config) (role : ShareRole) (before : ∀ s, (cfg s).Split)
    (C : ∀ s, (cfg s).Coalition) (q : ∀ s, (cfg s).History)
    (D : Observer (fun s => (cfg s).View)) (s : Nat) :
    advantage (real cfg role before C q) (simulator cfg role fun t => disclose (C t) (q t)) D s
      = 0 := by
  have h := accepts_of_coupling (real cfg role before C q)
    (simulator cfg role fun t => disclose (C t) (q t))
    (fun t => ⟨epochCoupling (cfg t).encode (cfg t).database role (before t) (C t) (q t),
      epoch_agrees (cfg t).encode (cfg t).database role (before t) (C t) (q t)⟩) D s
  simp only [advantage, h, Nat.sub_self, Nat.zero_add]

/-- Main security theorem for the repaired collision-free ideal-MPC epoch.
It holds for every observer, hence also for any efficient subclass. -/
theorem blockStore_security (cfg : Nat → Config) (role : ShareRole)
    (before : ∀ s, (cfg s).Split) (efficient : Observer (fun s => (cfg s).View) → Prop) :
    Private cfg efficient (real cfg role before) := by
  refine ⟨simulator cfg role, ?_⟩
  intro C q D _ d c
  exact ⟨0, fun k _ => by simp [advantage_zero]⟩

end Shark.Security
