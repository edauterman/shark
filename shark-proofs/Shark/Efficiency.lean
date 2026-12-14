import Shark.ProtocolShapes
import Shark.Reductions
import Shark.Circuits
import Shark.Explicit

/-! The top-level theorem with "efficient" defined. A test is efficient when
    polynomial-size circuits over the chosen basis compute it. The primitives
    are assumed hard against polynomial-size circuits over the same basis.

    Each reduction runs the protocol model around the challenge it is given
    and then applies the test. `Overhead` states that this surrounding
    computation is a circuit of bounded size. It is a premise about the cost of
    the protocol's own algorithms and is not proved here. -/
namespace Shark.EndToEnd
open Circuits Games
open PrimitiveCalls (Law)
open ConcreteSecurity (bit)
open PrimitiveBoundary (tapeLaw schedule)
open EpochBound (NegligibleRate)
open SecurityTheorem (Role)
open StashDPF (Lane)

variable (x : Parameters) (r : Role)

/-- The trial's test on a complete observation, with its own coins fixed. -/
def testAt (t : Trial x r) (a : t.Aux) : View x r × Wire x → Bool :=
  fun vw => t.test a x.known vw.1 vw.2

/-- For every value of its coins the test is a circuit of size at most `s`. -/
def TestSize (base : Basis) (t : Trial x r) (s : Nat) : Prop :=
  ∀ a, Computable base s (testAt x r t a)

/-- `f` is the trial's test applied to what a circuit of size at most `b`
    builds from the challenge. -/
def Wraps (base : Basis) (t : Trial x r) (b : Nat) {Y : Type} [Shape Y] (f : Y → Bool) : Prop :=
  ∃ (a : t.Aux) (B : Circuit base Y (View x r × Wire x)),
    B.size ≤ b ∧ ∀ y, f y = testAt x r t a (B.eval y)

theorem Wraps.computable {x : Parameters} {r : Role} {base : Basis} {t : Trial x r} {Y : Type} [Shape Y]
    {f : Y → Bool} (w : Wraps x r base t b f) (ts : TestSize x r base t s) :
    Computable base (b + s) f := by
  obtain ⟨a, B, hb, hf⟩ := w
  obtain ⟨C, hC, hs⟩ := ts a
  refine ⟨.comp B C, ?_, Nat.add_le_add hb hs⟩
  funext y
  simp only [Circuit.eval, hC, hf]

/-- The seed-expansion distinguisher with every coin fixed. -/
def prgSlice (e : Instantiation x r) (t : Trial x r) (u : Raw x r × t.Aux) (k : Key x r)
    (cs : List x.Coin) : StreamSpace x r → Bool := fun z =>
  let v := rawCore x r e t k ((opposite x r).put u.1 z)
  t.test u.2 x.known v (PrimitiveBoundary.decode e.sim (ports x r v) cs)

theorem prg_slices (e : Instantiation x r) (t : Trial x r) (z : StreamSpace x r) :
    prgDistinguisher x r e t z =
      (Law.uniform (realCoins x r t)).mean fun u => (Law.uniform e.keys).mean fun k =>
        (tapeLaw e.sim.coins (schedule x.m).length).mean fun cs => bit (prgSlice x r e t u k cs z) := by
  simp only [prgDistinguisher, ConcreteSecurity.simulated, ConcreteSecurity.expectation,
    PrimitiveBoundary.idealRun_decode]
  rfl

/-- Sample spaces of the three label functions, their ranges and the shuffle. -/
structure LabelSpaces (x : Parameters) where
  dKeys : NonemptyEnumeration x.D
  kKeys : NonemptyEnumeration x.K
  pKeys : NonemptyEnumeration x.P
  dTables : NonemptyEnumeration (Tags.Table x.n x.m x.G)
  sTables : NonemptyEnumeration (Fin x.n → x.G)
  pTables : NonemptyEnumeration (Fin x.m → x.G)
  layouts : NonemptyEnumeration (Layout x.n x.m)

variable {x} in
/-- Single-key PRF hardness of the three label functions at one circuit size. -/
def LabelSpaces.security (sp : LabelSpaces x) {base : Basis} {S : Nat} {ed es ep : Rat}
    (hd : PRFHard sp.dKeys sp.dTables x.db base S ed)
    (hs : PRFHard sp.kKeys sp.sTables x.stash base S es)
    (hp : PRFHard sp.pKeys sp.pTables x.pad base S ep) : LabelSecurity x :=
  ⟨sp.dKeys, sp.kKeys, sp.pKeys, sp.dTables, sp.sTables, sp.pTables, sp.layouts,
    prfSecurity hd, prfSecurity hs, prfSecurity hp⟩

/-- A property of each single-key adversary in the role's label hybrid. -/
def labelSteps (sp : LabelSpaces x) (P : (Tab : Type) → [Shape Tab] → PRFAdversary Tab → Prop) :
    (r : Role) → PRFAdversary (Table x r) → Prop
  | .data _, A =>
    P _ (PRFHybrid.dbStep x.stash x.pad sp.kKeys sp.pKeys sp.layouts A) ∧
    P _ (PRFHybrid.stashStep x.pad sp.pKeys sp.dTables sp.layouts A) ∧
    P _ (PRFHybrid.padStep sp.dTables sp.sTables sp.layouts A)
  | .dealer, A =>
    P _ (PRFHybrid.dealerStashStep x.pad sp.pKeys (pairs sp.dKeys sp.layouts) A) ∧
    P _ (PRFHybrid.dealerPadStep sp.sTables (pairs sp.dKeys sp.layouts) A)

/-- The same for tests on the full keyed tables, such as the collision test. -/
def collisionSteps (sp : LabelSpaces x) (P : (Tab : Type) → [Shape Tab] → PRFAdversary Tab → Prop) :
    (r : Role) → PRFAdversary (TagSetup.DataTape x.n x.m x.G) → Prop
  | .data _, A =>
    P _ (PRFHybrid.dbStep x.stash x.pad sp.kKeys sp.pKeys sp.layouts A) ∧
    P _ (PRFHybrid.stashStep x.pad sp.pKeys sp.dTables sp.layouts A) ∧
    P _ (PRFHybrid.padStep sp.dTables sp.sTables sp.layouts A)
  | .dealer, A =>
    P _ (PRFHybrid.collisionDbStep x.stash x.pad sp.kKeys sp.pKeys sp.layouts A) ∧
    P _ (PRFHybrid.collisionStashStep x.pad sp.pKeys sp.dTables sp.layouts A) ∧
    P _ (PRFHybrid.collisionPadStep sp.dTables sp.sTables sp.layouts A)

theorem labelSteps_mono (sp : LabelSpaces x) {P Q : (Tab : Type) → [Shape Tab] → PRFAdversary Tab → Prop}
    (imp : ∀ Tab [Shape Tab] A, P Tab A → Q Tab A) (A : PRFAdversary (Table x r))
    (h : labelSteps x sp P r A) : labelSteps x sp Q r A := by
  cases r
  · exact ⟨imp _ _ h.1, imp _ _ h.2.1, imp _ _ h.2.2⟩
  · exact ⟨imp _ _ h.1, imp _ _ h.2⟩

theorem label_admits (sp : LabelSpaces x) {base : Basis} {S : Nat} {ed es ep : Rat}
    (hd : PRFHard sp.dKeys sp.dTables x.db base S ed)
    (hs : PRFHard sp.kKeys sp.sTables x.stash base S es)
    (hp : PRFHard sp.pKeys sp.pTables x.pad base S ep)
    (e : Instantiation x r) (A : PRFAdversary (Table x r))
    (h : labelSteps x sp (fun _ _ B => Small base S B) r A) :
    (((sp.security hd hs hp).label r e).admits A) := by
  cases r <;> exact h

theorem collision_admits (sp : LabelSpaces x) {base : Basis} {S : Nat} {ed es ep : Rat}
    (hd : PRFHard sp.dKeys sp.dTables x.db base S ed)
    (hs : PRFHard sp.kKeys sp.sTables x.stash base S es)
    (hp : PRFHard sp.pKeys sp.pTables x.pad base S ep)
    (e : Instantiation x r) (A : PRFAdversary (TagSetup.DataTape x.n x.m x.G))
    (h : collisionSteps x sp (fun _ _ B => Small base S B) r A) :
    (((sp.security hd hs hp).collision r e).admits A) := by
  cases r <;> exact h

/-- What each reduction does besides running the trial's test, bounded by a
    circuit of size `b`: build the observation from a candidate stream, from a
    challenge DPF key, or from a challenge label table. -/
structure Overhead (base : Basis) (sp : LabelSpaces x) (e : Instantiation x r) (t : Trial x r)
    (b : Nat) : Prop where
  stream : ∀ u k cs, Wraps x r base t b (prgSlice x r e t u k cs)
  dpf : ∀ cs i l c0 rr, Wraps x r base t b ((dpfAdversary x r e t cs i l c0).guess rr)
  label : ∀ cs, labelSteps x sp (fun _ _ A => ∀ rr, Wraps x r base t b (A.test rr)) r
    (labelAdversary x r e t cs)

private theorem negligible_sum (f g : Nat → Rat) (hf : NegligibleRate f) (hg : NegligibleRate g) :
    NegligibleRate (fun l => f l + g l) :=
  EpochBound.negligible_transfer _ f g (fun _ => Rat.le_refl) hf hg

private theorem le_add_right (a b : Rat) (h : 0 ≤ b) : a ≤ a + b := by grind only
private theorem le_add_left (a b : Rat) (h : 0 ≤ a) : b ≤ a + b := by grind only

/-- The trial's test is computed by circuits of polynomial size. -/
def Efficient (cfg : Nat → Parameters) (role : Role) (base : Nat → Basis)
    (t : ∀ l, Trial (cfg l) role) : Prop :=
  ∃ s, Polynomial s ∧ ∀ l, TestSize (cfg l) role (base l) (t l) (s l)

/-- The reductions add only polynomial-size circuitry around the test. -/
def ProtocolCost (cfg : Nat → Parameters) (role : Role) (base : Nat → Basis)
    (sp : ∀ l, LabelSpaces (cfg l)) (inst : ∀ l, Instantiation (cfg l) role)
    (t : ∀ l, Trial (cfg l) role) : Prop :=
  ∃ b, Polynomial b ∧ ∀ l, Overhead (cfg l) role (base l) (sp l) (inst l) (t l) (b l)

/-- The label-collision test has negligible advantage: it is a fixed
    polynomial-size test on the label tables, so the three label functions'
    hardness applies to it directly. -/
theorem collision_negligible (cfg : Nat → Parameters) (role : Role)
    (inst : ∀ l, Instantiation (cfg l) role) (base : Nat → Basis)
    (sp : ∀ l, LabelSpaces (cfg l))
    (prfDb : ∀ S, Polynomial S → ∃ eps, NegligibleRate eps ∧ ∀ l,
      PRFHard (sp l).dKeys (sp l).dTables (cfg l).db (base l) (S l) (eps l))
    (prfStash : ∀ S, Polynomial S → ∃ eps, NegligibleRate eps ∧ ∀ l,
      PRFHard (sp l).kKeys (sp l).sTables (cfg l).stash (base l) (S l) (eps l))
    (prfPad : ∀ S, Polynomial S → ∃ eps, NegligibleRate eps ∧ ∀ l,
      PRFHard (sp l).pKeys (sp l).pTables (cfg l).pad (base l) (S l) (eps l))
    (collisionCost : ∃ c, Polynomial c ∧ ∀ l, collisionSteps (cfg l) (sp l)
      (fun _ _ A => Small (base l) (c l) A) role (collisionAdversary (cfg l))) :
    NegligibleRate (fun l => collisionTest (cfg l) role (inst l)) := by
  obtain ⟨c, pc, cc⟩ := collisionCost
  obtain ⟨eD, nD, hD⟩ := prfDb c pc
  obtain ⟨eS, nS, hS⟩ := prfStash c pc
  obtain ⟨eP, nP, hP⟩ := prfPad c pc
  apply negligible_of_le _
    (fun l => ((((sp l).security (hD l) (hS l) (hP l)).collision role (inst l)).rate))
  · intro l
    rw [collision_eq]
    exact (((sp l).security (hD l) (hS l) (hP l)).collision role (inst l)).secure _
      (collision_admits (cfg l) role (sp l) (hD l) (hS l) (hP l) (inst l) _ (cc l))
  · cases role
    · exact negligible_sum _ _ (negligible_sum _ _ nD nS) nP
    · exact negligible_sum _ _ (negligible_sum _ _ nD nS) nP

/-- Block-store privacy against polynomial-size circuits.

    `Efficient` is a definition. The PRG, the three PRFs and the two DPFs are
    assumed hard in the usual non-uniform sense: for every polynomial size
    bound there is a negligible bound on the advantage of every circuit of
    that size. The remaining cost premises concern the protocol model itself:
    `ProtocolCost` for the reductions and `collisionCost` for the fixed
    collision test. -/
theorem packed_epoch_security_circuits_simulate (cfg : Nat → Parameters) (role : Role)
    (inst : ∀ l, Instantiation (cfg l) role) (base : Nat → Basis)
    (sp : ∀ l, LabelSpaces (cfg l))
    (genT : ∀ l, NonemptyEnumeration (cfg l).tagDPF.Coins)
    (genW : ∀ l, NonemptyEnumeration (cfg l).wordDPF.Coins)
    (slots : ∃ a z : Nat, ∀ l, (cfg l).m ≤ a*(l+1)^z)
    (goldPos : ∀ l, 0 ≤ (inst l).goldError)
    (goldSmall : NegligibleRate (fun l => (inst l).goldError))
    (channelPos : ∀ l, 0 ≤ (inst l).channelError)
    (channelSmall : NegligibleRate (fun l => (inst l).channelError))
    (prg : ∀ S, Polynomial S → ∃ eps, NegligibleRate eps ∧ ∀ l,
      PRGHard (inst l).hidden (inst l).streams (expanded (cfg l) role) (base l) (S l) (eps l))
    (dpfT : ∀ S, Polynomial S → ∃ eps, NegligibleRate eps ∧ ∀ l side,
      DPFHard (cfg l).tagDPF side (genT l) (base l) (S l) (eps l))
    (dpfW : ∀ S, Polynomial S → ∃ eps, NegligibleRate eps ∧ ∀ l side,
      DPFHard (cfg l).wordDPF side (genW l) (base l) (S l) (eps l))
    (prfDb : ∀ S, Polynomial S → ∃ eps, NegligibleRate eps ∧ ∀ l,
      PRFHard (sp l).dKeys (sp l).dTables (cfg l).db (base l) (S l) (eps l))
    (prfStash : ∀ S, Polynomial S → ∃ eps, NegligibleRate eps ∧ ∀ l,
      PRFHard (sp l).kKeys (sp l).sTables (cfg l).stash (base l) (S l) (eps l))
    (prfPad : ∀ S, Polynomial S → ∃ eps, NegligibleRate eps ∧ ∀ l,
      PRFHard (sp l).pKeys (sp l).pTables (cfg l).pad (base l) (S l) (eps l))
    (collisionCost : ∃ c, Polynomial c ∧ ∀ l, collisionSteps (cfg l) (sp l)
      (fun _ _ A => Small (base l) (c l) A) role (collisionAdversary (cfg l)))
    (range : NegligibleRate (fun l => SecurityTheorem.birthday (cfg l).toParameters)) :
    ∀ t, Efficient cfg role base t → ProtocolCost cfg role base sp inst t →
      (∀ l, WellFormed (cfg l) role (inst l) (t l)) →
      NegligibleRate (fun l =>
        (realProbability (cfg l) role (inst l) (t l) -
          idealProbability (cfg l) role (inst l) (t l)
            (simulate (cfg l) role (inst l).sim)).abs) := by
  refine fun t he hc wf => packed_epoch_security_simulate cfg role inst
    (fun t => Efficient cfg role base t ∧ ProtocolCost cfg role base sp inst t)
    slots goldPos goldSmall channelPos channelSmall ?_ ?_ ?_ ?_ range t ⟨he, hc⟩ wf
  · -- seed expansion
    rintro t ⟨⟨s, ps, ts⟩, ⟨b, pb, oh⟩⟩
    obtain ⟨eps, neg, hard⟩ := prg (fun l => b l + s l) (pb.add ps)
    apply negligible_of_le _ eps _ neg
    intro l
    rw [stream_eq]
    exact prg_average (hard l) _ _ _ (fun u k cs => prgSlice (cfg l) role (inst l) (t l) u k cs) _
      (prg_slices (cfg l) role (inst l) (t l))
      (fun u k cs => ((oh l).stream u k cs).computable (ts l))
  · -- the 4m single-key DPF steps
    rintro t ⟨⟨s, ps, ts⟩, ⟨b, pb, oh⟩⟩
    obtain ⟨eT, nT, hT⟩ := dpfT (fun l => b l + s l) (pb.add ps)
    obtain ⟨eW, nW, hW⟩ := dpfW (fun l => b l + s l) (pb.add ps)
    have posT (l : Nat) : 0 ≤ eT l := by
      have z := hT l .left 0 0 (.const true) (Nat.zero_le _)
      simpa only [Rat.sub_self, Rat.abs_zero] using z
    have posW (l : Nat) : 0 ≤ eW l := by
      have z := hW l .left 0 0 (.const true) (Nat.zero_le _)
      simpa only [Rat.sub_self, Rat.abs_zero] using z
    let sec (l : Nat) : DPFSecurity (cfg l).tagDPF (cfg l).wordDPF :=
      dpfSecurity (S := b l + s l) (eps := eT l + eW l)
        (fun side x0 x1 C hC => Rat.le_trans (hT l side x0 x1 C hC) (le_add_right _ _ (posW l)))
        (fun side x0 x1 C hC => Rat.le_trans (hW l side x0 x1 C hC) (le_add_left _ _ (posT l)))
    refine ⟨fun l => eT l + eW l, fun l => Rat.add_nonneg (posT l) (posW l),
      negligible_sum _ _ nT nW, ?_⟩
    intro l cs j hj
    obtain ⟨i, lane, rfl⟩ := DPFReduction.cut_cases j _ hj
    dsimp only
    rw [dpf_gap (cfg l) role (inst l) (t l) cs i lane ((sec l).gen lane) ((sec l).coin lane)]
    exact (sec l).lane lane _ (dpfSecurity_admits _ _ lane _
      (fun rr => ((oh l).dpf cs i lane _ rr).computable (ts l)))
  · -- label tables
    rintro t ⟨⟨s, ps, ts⟩, ⟨b, pb, oh⟩⟩
    obtain ⟨eD, nD, hD⟩ := prfDb (fun l => b l + s l) (pb.add ps)
    obtain ⟨eS, nS, hS⟩ := prfStash (fun l => b l + s l) (pb.add ps)
    obtain ⟨eP, nP, hP⟩ := prfPad (fun l => b l + s l) (pb.add ps)
    refine ⟨fun l => ((((sp l).security (hD l) (hS l) (hP l)).label role (inst l)).rate), ?_, ?_⟩
    · cases role
      · exact negligible_sum _ _ (negligible_sum _ _ nD nS) nP
      · exact negligible_sum _ _ nS nP
    · intro l cs
      rw [label_eq]
      exact (((sp l).security (hD l) (hS l) (hP l)).label role (inst l)).secure _
        (label_admits (cfg l) role (sp l) (hD l) (hS l) (hP l) (inst l) _
          (labelSteps_mono (cfg l) role (sp l)
            (fun _ _ A w rr => (w rr).computable (ts l)) _ ((oh l).label cs)))
  · -- label collisions
    exact collision_negligible cfg role inst base sp prfDb prfStash prfPad collisionCost

/-- The same statement, saying only that a simulator exists. -/
theorem packed_epoch_security_circuits (cfg : Nat → Parameters) (role : Role)
    (inst : ∀ l, Instantiation (cfg l) role) (base : Nat → Basis)
    (sp : ∀ l, LabelSpaces (cfg l))
    (genT : ∀ l, NonemptyEnumeration (cfg l).tagDPF.Coins)
    (genW : ∀ l, NonemptyEnumeration (cfg l).wordDPF.Coins)
    (slots : ∃ a z : Nat, ∀ l, (cfg l).m ≤ a*(l+1)^z)
    (goldPos : ∀ l, 0 ≤ (inst l).goldError)
    (goldSmall : NegligibleRate (fun l => (inst l).goldError))
    (channelPos : ∀ l, 0 ≤ (inst l).channelError)
    (channelSmall : NegligibleRate (fun l => (inst l).channelError))
    (prg : ∀ S, Polynomial S → ∃ eps, NegligibleRate eps ∧ ∀ l,
      PRGHard (inst l).hidden (inst l).streams (expanded (cfg l) role) (base l) (S l) (eps l))
    (dpfT : ∀ S, Polynomial S → ∃ eps, NegligibleRate eps ∧ ∀ l side,
      DPFHard (cfg l).tagDPF side (genT l) (base l) (S l) (eps l))
    (dpfW : ∀ S, Polynomial S → ∃ eps, NegligibleRate eps ∧ ∀ l side,
      DPFHard (cfg l).wordDPF side (genW l) (base l) (S l) (eps l))
    (prfDb : ∀ S, Polynomial S → ∃ eps, NegligibleRate eps ∧ ∀ l,
      PRFHard (sp l).dKeys (sp l).dTables (cfg l).db (base l) (S l) (eps l))
    (prfStash : ∀ S, Polynomial S → ∃ eps, NegligibleRate eps ∧ ∀ l,
      PRFHard (sp l).kKeys (sp l).sTables (cfg l).stash (base l) (S l) (eps l))
    (prfPad : ∀ S, Polynomial S → ∃ eps, NegligibleRate eps ∧ ∀ l,
      PRFHard (sp l).pKeys (sp l).pTables (cfg l).pad (base l) (S l) (eps l))
    (collisionCost : ∃ c, Polynomial c ∧ ∀ l, collisionSteps (cfg l) (sp l)
      (fun _ _ A => Small (base l) (c l) A) role (collisionAdversary (cfg l)))
    (range : NegligibleRate (fun l => SecurityTheorem.birthday (cfg l).toParameters)) :
    ∃ sampler : ∀ l, TapeSimulator (cfg l) role,
      ∀ t, Efficient cfg role base t → ProtocolCost cfg role base sp inst t →
        (∀ l, WellFormed (cfg l) role (inst l) (t l)) →
        NegligibleRate (fun l =>
          (realProbability (cfg l) role (inst l) (t l) -
            idealProbability (cfg l) role (inst l) (t l) (sampler l)).abs) :=
  ⟨fun l => simulate (cfg l) role (inst l).sim,
    packed_epoch_security_circuits_simulate cfg role inst base sp genT genW slots goldPos goldSmall
      channelPos channelSmall prg dpfT dpfW prfDb prfStash prfPad collisionCost range⟩

end Shark.EndToEnd
