import Shark.Builders
import Shark.CollisionCost
import Shark.LabelCost
import Shark.SimulatorCost
import Shark.StreamCost

/-! The circuit-level theorem with the reductions' cost proved.

    `Gates` lists the elementary operations a circuit may use: ring
    arithmetic on tags and words, label comparison, multiplexers, the point
    functions' algorithms, the label embedding, and building and reading the
    model's records. Each is charged the unit cost; none is free. `SimOps`
    adds one unit-cost gate for each call of the Gold and transport wire
    simulators. From these, the three reductions and the collision test are
    derived as circuits of fixed polynomial size, so the theorem assumes
    neither `ProtocolCost` nor a cost for the collision test.

    The trial supplies a test and a failure handler for keys with a label
    collision. Both must be polynomial-size: `Efficient` and `BadRunCost`. -/
namespace Shark.EndToEnd
open Circuits Games
open EpochBound (NegligibleRate)
open SecurityTheorem (Role)

/-- The trial's failure run is computed by circuits of polynomial size. -/
def BadRunCost (cfg : Nat → Parameters) (role : Role) (base : Nat → Basis)
    (inst : ∀ l, Instantiation (cfg l) role) (t : ∀ l, Trial (cfg l) role) : Prop :=
  ∃ b, Polynomial b ∧ ∀ l, BadRunSize (cfg l) role (base l) (inst l) (t l) (b l)

/-- Replaying the wire simulators on a view has polynomial size. One gate
    per wire-simulator call gives this (`replayCost_of_simOps`). So does a
    model whose wires are constants (`replayCost_ideal` in `Experiment`). -/
def ReplayCost (cfg : Nat → Parameters) (role : Role) (base : Nat → Basis)
    (inst : ∀ l, Instantiation (cfg l) role) : Prop :=
  ∃ c, Polynomial c ∧ ∀ l, Replays (cfg l) role (base l) (inst l) (c l)

theorem replayCost_of_simOps (cfg : Nat → Parameters) (role : Role)
    (inst : ∀ l, Instantiation (cfg l) role) (base : Nat → Basis)
    (v : Nat → Nat → Nat) (vpoly : ∀ i, Polynomial (fun l => v l i))
    (gates : ∀ l, Gates (base l) (v l) (cfg l))
    (sims : ∀ l, SimOps (base l) (v l) (inst l).sim) : ReplayCost cfg role base inst := by
  obtain ⟨R, h⟩ := replays_of_simOps
  exact ⟨fun l => R.eval (v l), R.polynomial v vpoly,
    fun l => h (cfg l) (base l) (v l) (gates l) role (inst l) (sims l)⟩

/-- Each reduction is the trial's test after a polynomial-size circuit. -/
theorem protocol_cost (cfg : Nat → Parameters) (role : Role)
    (inst : ∀ l, Instantiation (cfg l) role) (base : Nat → Basis)
    (v : Nat → Nat → Nat) (vpoly : ∀ i, Polynomial (fun l => v l i))
    (gates : ∀ l, Gates (base l) (v l) (cfg l))
    (replay : ReplayCost cfg role base inst)
    (sp : ∀ l, LabelSpaces (cfg l)) (t : ∀ l, Trial (cfg l) role)
    (bad : BadRunCost cfg role base inst t) : ProtocolCost cfg role base sp inst t := by
  obtain ⟨Rs, hs⟩ := stream_overhead
  obtain ⟨Rd, hd⟩ := dpf_overhead
  obtain ⟨Rl, hl⟩ := label_overhead
  obtain ⟨b, pb, hb⟩ := bad
  obtain ⟨c, pc, hc⟩ := replay
  refine ⟨fun l => ((Rs.eval (v l) + c l) + b l) + (Rd.eval (v l) + (Rl.eval (v l) + c l)),
    (((Rs.polynomial v vpoly).add pc).add pb).add
      ((Rd.polynomial v vpoly).add ((Rl.polynomial v vpoly).add pc)),
    fun l => ?_⟩
  exact ⟨fun u k cs => (hs (cfg l) (base l) (v l) (gates l) role (inst l) (c l) (hc l) (t l) (b l)
      (hb l) u k cs).mono (by dsimp only; omega),
    fun cs i lane c0 rr => (hd (cfg l) (base l) (v l) (gates l) role (inst l) (t l) cs i lane c0
      rr).mono (by dsimp only; omega),
    fun cs => labelSteps_mono (cfg l) role (sp l) (fun _ _ A w rr => (w rr).mono (by dsimp only; omega)) _
      (hl (cfg l) (base l) (v l) (gates l) role (inst l) (c l) (hc l) (t l) (sp l) cs)⟩

/-- One negligible advantage envelope for every circuit of a given polynomial
    size, simultaneously at all security parameters. -/
def HardAtPolynomialSize (game : Nat → Nat → Rat → Prop) : Prop :=
  ∀ size, Polynomial size → ∃ eps, NegligibleRate eps ∧ ∀ l, game l (size l) (eps l)

/-- Privacy of the role-projected epoch experiment. The simulator is named
    before any trial, including its request history, corruption set and test.
    The three trial hypotheses are explicit because they limit the conclusion.
    The efficiency of generating the ideal distribution is a separate question. -/
def EpochPrivacy (cfg : Nat → Parameters) (role : Role)
    (inst : ∀ l, Instantiation (cfg l) role) (base : Nat → Basis) : Prop :=
  ∀ t, Efficient cfg role base t → BadRunCost cfg role base inst t →
    (∀ l, WellFormed (cfg l) role (inst l) (t l)) →
    NegligibleRate (fun l =>
      (realProbability (cfg l) role (inst l) (t l) -
        idealProbability (cfg l) role (inst l) (t l) (simulate (cfg l) role (inst l).sim)).abs)

/-- Block-store privacy against polynomial-size circuits over a basis that
    offers the gates in `Gates`, for an instantiation whose wire replay has
    polynomial size. The simulator is `simulate`: it receives only the indices
    requested by colluding clients, uniform label tables, an independent tape
    and the wire simulators' coins. The unit gate cost `v l 0` and the
    dimension bounds `v l 1`, `v l 2`, `v l 3` are polynomial in the security
    parameter. The reduction sizes are derived in this basis. -/
theorem packed_epoch_security_replays (cfg : Nat → Parameters) (role : Role)
    (inst : ∀ l, Instantiation (cfg l) role) (base : Nat → Basis)
    (v : Nat → Nat → Nat) (vpoly : ∀ i, Polynomial (fun l => v l i))
    (gates : ∀ l, Gates (base l) (v l) (cfg l))
    (replay : ReplayCost cfg role base inst)
    (sp : ∀ l, LabelSpaces (cfg l))
    (genT : ∀ l, NonemptyEnumeration (cfg l).tagDPF.Coins)
    (genW : ∀ l, NonemptyEnumeration (cfg l).wordDPF.Coins)
    (slots : ∃ a z : Nat, ∀ l, (cfg l).m ≤ a*(l+1)^z)
    (goldPos : ∀ l, 0 ≤ (inst l).goldError)
    (goldSmall : NegligibleRate (fun l => (inst l).goldError))
    (channelPos : ∀ l, 0 ≤ (inst l).channelError)
    (channelSmall : NegligibleRate (fun l => (inst l).channelError))
    (prg : HardAtPolynomialSize (fun l => PRGHard (inst l).hidden (inst l).streams
      (expanded (cfg l) role) (base l)))
    (dpfT : HardAtPolynomialSize (fun l size eps => ∀ side,
      DPFHard (cfg l).tagDPF side (genT l) (base l) size eps))
    (dpfW : HardAtPolynomialSize (fun l size eps => ∀ side,
      DPFHard (cfg l).wordDPF side (genW l) (base l) size eps))
    (prfDb : HardAtPolynomialSize (fun l => PRFHard (sp l).dKeys (sp l).dTables (cfg l).db (base l)))
    (prfStash : HardAtPolynomialSize (fun l => PRFHard (sp l).kKeys (sp l).sTables (cfg l).stash (base l)))
    (prfPad : HardAtPolynomialSize (fun l => PRFHard (sp l).pKeys (sp l).pTables (cfg l).pad (base l)))
    (range : NegligibleRate (fun l => SecurityTheorem.birthday (cfg l).toParameters)) :
    EpochPrivacy cfg role inst base := by
  obtain ⟨Rc, hc⟩ := collision_cost
  intro t he hb wf
  exact packed_epoch_security_circuits_simulate cfg role inst base sp genT genW slots
    goldPos goldSmall channelPos channelSmall prg dpfT dpfW prfDb prfStash prfPad
    ⟨fun l => Rc.eval (v l), Rc.polynomial v vpoly,
      fun l => hc (cfg l) (base l) (v l) (gates l) (sp l) role⟩ range t he
    (protocol_cost cfg role inst base v vpoly gates replay sp t hb) wf

/-- The same with the wire replay built from one gate per wire-simulator
    call (`SimOps`), each at the unit gate cost. -/
theorem packed_epoch_security_gates (cfg : Nat → Parameters) (role : Role)
    (inst : ∀ l, Instantiation (cfg l) role) (base : Nat → Basis)
    (v : Nat → Nat → Nat) (vpoly : ∀ i, Polynomial (fun l => v l i))
    (gates : ∀ l, Gates (base l) (v l) (cfg l))
    (sims : ∀ l, SimOps (base l) (v l) (inst l).sim)
    (sp : ∀ l, LabelSpaces (cfg l))
    (genT : ∀ l, NonemptyEnumeration (cfg l).tagDPF.Coins)
    (genW : ∀ l, NonemptyEnumeration (cfg l).wordDPF.Coins)
    (slots : ∃ a z : Nat, ∀ l, (cfg l).m ≤ a*(l+1)^z)
    (goldPos : ∀ l, 0 ≤ (inst l).goldError)
    (goldSmall : NegligibleRate (fun l => (inst l).goldError))
    (channelPos : ∀ l, 0 ≤ (inst l).channelError)
    (channelSmall : NegligibleRate (fun l => (inst l).channelError))
    (prg : HardAtPolynomialSize (fun l => PRGHard (inst l).hidden (inst l).streams
      (expanded (cfg l) role) (base l)))
    (dpfT : HardAtPolynomialSize (fun l size eps => ∀ side,
      DPFHard (cfg l).tagDPF side (genT l) (base l) size eps))
    (dpfW : HardAtPolynomialSize (fun l size eps => ∀ side,
      DPFHard (cfg l).wordDPF side (genW l) (base l) size eps))
    (prfDb : HardAtPolynomialSize (fun l => PRFHard (sp l).dKeys (sp l).dTables (cfg l).db (base l)))
    (prfStash : HardAtPolynomialSize (fun l => PRFHard (sp l).kKeys (sp l).sTables (cfg l).stash (base l)))
    (prfPad : HardAtPolynomialSize (fun l => PRFHard (sp l).pKeys (sp l).pTables (cfg l).pad (base l)))
    (range : NegligibleRate (fun l => SecurityTheorem.birthday (cfg l).toParameters)) :
    EpochPrivacy cfg role inst base :=
  packed_epoch_security_replays cfg role inst base v vpoly gates
    (replayCost_of_simOps cfg role inst base v vpoly gates sims) sp genT genW slots goldPos goldSmall
    channelPos channelSmall prg dpfT dpfW prfDb prfStash prfPad range

/-- For each fixed disclosure and wire-coin list, one polynomial-size circuit
    maps the label table and normalized tape to the simulated transcript.
    The choice of circuit may depend on both fixed values. -/
theorem simulator_polynomial (cfg : Nat → Parameters) (role : Role)
    (inst : ∀ l, Instantiation (cfg l) role) (base : Nat → Basis)
    (v : Nat → Nat → Nat) (vpoly : ∀ i, Polynomial (fun l => v l i))
    (gates : ∀ l, Gates (base l) (v l) (cfg l))
    (simGates : ∀ l, SimGates (base l) (v l) (cfg l))
    (sims : ∀ l, SimOps (base l) (v l) (inst l).sim) :
    ∃ c, Polynomial c ∧ ∀ l (leak : Leakage (cfg l).n (cfg l).m) (cs : List (cfg l).Coin),
      Computable (base l) (c l) (fun kt : Table (cfg l) role × Norm (cfg l) role =>
        simulate (cfg l) role (inst l).sim leak kt.1 kt.2 cs) := by
  obtain ⟨R, h⟩ := simulator_cost
  obtain ⟨c, pc, hc⟩ := replayCost_of_simOps cfg role inst base v vpoly gates sims
  exact ⟨fun l => R.eval (v l) + c l, (R.polynomial v vpoly).add pc, fun l leak cs =>
    h (cfg l) (base l) (v l) (gates l) (simGates l) role (inst l) (c l) (hc l) leak cs⟩

end Shark.EndToEnd
