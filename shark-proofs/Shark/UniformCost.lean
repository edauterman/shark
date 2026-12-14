import Shark.UniformSim
import Shark.BlockStorePrivacy
import Shark.Correct

/-! The simulators of `BlockStorePrivacy` as circuits.

    For each role, one circuit of polynomial size maps the disclosed indices
    and the simulator's coins to the simulated view. The disclosure is an
    input of the circuit, so the same circuit serves every request history. -/
namespace Shark.Protocol
open StashDPF (Tag Word)
open EndToEnd
open SecurityTheorem (Role)
open Channels (Known)
open Circuits

/-- What assembling a simulator's output needs, each at the unit cost:
    building the pair of seeds, and reading the fields that its view keeps. -/
structure OutputGates (base : Basis) (v : Nat → Nat) (M : Model) : Prop where
  known : base.Has (fun p : M.Seed × M.Seed => (⟨p.1, p.2⟩ : Known M.Seed)) (v 0)
  publicTags : base.Has (fun t : TagSetup.DataView M.n M.m M.G => t.publicTags) (v 0)
  dbKey : base.Has (fun t : TagSetup.DealerView M.n M.m M.G M.D => t.dbKey) (v 0)
  layout : base.Has (fun t : TagSetup.DealerView M.n M.m M.G M.D => t.layout) (v 0)
  shareKey : base.Has (fun s : Shares M => s.key) (v 0)
  shareBlocks : base.Has (fun s : Shares M => s.blocks) (v 0)
  shareDummy : base.Has (fun s : Shares M => s.dbDummy) (v 0)

/-- A data server's simulator is one circuit in the disclosure and its coins. -/
theorem dataSim_computable : ∃ R : Poly, ∀ (M : Model) (side : Beaver.Side) (base : Basis)
    (v : Nat → Nat) (seed : M.Seed) (_ : Gates base v (M.params ⟨seed, seed⟩))
    (_ : SimGates base v (M.params ⟨seed, seed⟩))
    (_ : UniformGates base v (M.params ⟨seed, seed⟩)) (_ : OutputGates base v M),
    Computable base (R.eval v)
      (fun inp : Leakage M.n M.m × DataSimCoins M => dataSim side inp.1 inp.2) := by
  obtain ⟨R1, h1⟩ := uniform_data_first
  obtain ⟨R2, h2⟩ := uniform_data_second
  refine ⟨(R1.add R2).add ((Poly.var 0).add (.var 0)),
    fun M side base v seed gates simGates uniGates out => ?_⟩
  have core : PComp base v (R1.add R2)
      (fun inp : Leakage M.n M.m × DataSimCoins M =>
        PackedConcrete.dataSimulator M.tagDPF M.wordDPF M.store M.words M.expand
          ⟨inp.2.1.1, inp.2.1.2⟩ side inp.1 inp.2.2.1 inp.2.2.2) := by
    cases side
    · exact (h1 (M.params ⟨seed, seed⟩) base v gates simGates uniGates).le
        (by simp only [Poly.eval]; omega)
    · exact (h2 (M.params ⟨seed, seed⟩) base v gates simGates uniGates).le
        (by simp only [Poly.eval]; omega)
  obtain ⟨Cc, ec, sc⟩ := core
  obtain ⟨gk, ek, ck⟩ := out.known
  obtain ⟨gt, et, ct⟩ := out.publicTags
  refine ⟨.pair (.comp (.comp .snd .fst) (.gate gk))
    (.comp Cc (.pair (.pair (.comp (.comp .fst .fst) (.gate gt))
      (.pair (.comp (.comp .fst .snd) .fst) (.comp (.comp .fst .snd) .snd))) .snd)), ?_, ?_⟩
  · funext inp
    simp only [Circuit.eval, ec, ek, et]
    rfl
  · simp only [Circuit.size, Poly.eval] at sc ⊢
    omega

/-- The shuffler's simulator is one circuit in the disclosure and its coins. -/
theorem dealerSim_computable : ∃ R : Poly, ∀ (M : Model) (base : Basis) (v : Nat → Nat)
    (seed : M.Seed) (_ : Gates base v (M.params ⟨seed, seed⟩))
    (_ : SimGates base v (M.params ⟨seed, seed⟩))
    (_ : UniformGates base v (M.params ⟨seed, seed⟩)) (_ : OutputGates base v M),
    Computable base (R.eval v)
      (fun inp : Leakage M.n M.m × DealerSimCoins M => dealerSim inp.1 inp.2) := by
  obtain ⟨R, h⟩ := uniform_dealer
  refine ⟨R.add ((Poly.var 0).add ((Poly.var 0).add ((Poly.var 0).add ((Poly.var 0).add
    ((Poly.var 0).add (.var 0)))))), fun M base v seed gates simGates uniGates out => ?_⟩
  obtain ⟨Cc, ec, sc⟩ := h (M.params ⟨seed, seed⟩) base v gates simGates uniGates
  obtain ⟨gk, ek, ck⟩ := out.known
  obtain ⟨g1, e1, c1⟩ := out.dbKey
  obtain ⟨g2, e2, c2⟩ := out.layout
  obtain ⟨g3, e3, c3⟩ := out.shareKey
  obtain ⟨g4, e4, c4⟩ := out.shareBlocks
  obtain ⟨g5, e5, c5⟩ := out.shareDummy
  refine ⟨.pair (.comp (.comp .snd .fst) (.gate gk))
    (.pair
      (.comp (.comp (.comp .snd .snd) .fst)
        (.pair (.comp (.gate g3) .fst) (.pair (.gate g4) (.gate g5))))
      (.comp (.comp (.pair .fst (.pair (.comp .snd .fst) (.comp (.comp .snd .snd) .snd))) Cc)
        (.pair (.pair (.comp (.comp .fst .fst) (.gate g1))
          (.pair (.comp (.comp .fst .fst) (.gate g2)) (.comp .fst .snd))) .snd))), ?_, ?_⟩
  · funext inp
    simp only [Circuit.eval, ec, ek, e1, e2, e3, e4, e5]
    rfl
  · simp only [Circuit.size, Poly.eval] at sc ⊢
    omega

/-! ### The statements with the simulator's cost proved -/

/-- The gate catalogue the statements assume at one security parameter.
    None of it depends on the corrupt party's seeds. -/
structure Catalogue (base : Basis) (v : Nat → Nat) (M : Model) : Prop where
  gates : ∀ ks, Gates base v (M.params ks)
  sim : ∀ ks, SimGates base v (M.params ks)
  uniform : ∀ ks, UniformGates base v (M.params ks)
  output : OutputGates base v M

open EpochBound (NegligibleRate) in
/-- **Privacy against a corrupt data server.** For either data server and any
    set of colluding request slots, the execution in `Protocol` satisfies
    Appendix A's definition in the hybrid model: the simulator `dataSim` is
    one polynomial-size circuit that takes the disclosed indices as input,
    and no polynomial-size circuit family over `base` tells its output from
    the joint view of the server and the colluding clients.

    Assumptions: the seed expansion, the three label functions and the two
    point-function schemes are hard against polynomial-size circuits over
    `base`; the basis offers the gate catalogue; the dimensions and unit gate
    cost are polynomial; the birthday term is negligible. -/
theorem data_server_private (M : Nat → Model) (side : Beaver.Side)
    (C : ∀ l, Fin (M l).m → Bool) (base : Nat → Basis) (v : Nat → Nat → Nat)
    (vpoly : ∀ i, Polynomial (fun l => v l i))
    (cat : ∀ l, Catalogue (base l) (v l) (M l))
    (sp : ∀ l, Sampling (M l)) (kv : ∀ l, KeyValue (M l)) (ms : ∀ l, DataSpaces (M l))
    (labels : ∀ l, Labels (M l))
    (genT : ∀ l, NonemptyEnumeration (M l).tagDPF.Coins)
    (genW : ∀ l, NonemptyEnumeration (M l).wordDPF.Coins)
    (slots : ∃ a z : Nat, ∀ l, (M l).m ≤ a*(l+1)^z)
    (prg : HardAtPolynomialSize (fun l => PRGHard (sp l).seeds (ms l).streams
      (PackedSeeds.dataExpansion side (M l).expand) (base l)))
    (dpfT : HardAtPolynomialSize (fun l size eps => ∀ sd,
      DPFHard (M l).tagDPF sd (genT l) (base l) size eps))
    (dpfW : HardAtPolynomialSize (fun l size eps => ∀ sd,
      DPFHard (M l).wordDPF sd (genW l) (base l) size eps))
    (prfDb : HardAtPolynomialSize (fun l =>
      PRFHard (labels l).dKeys (labels l).dTables (M l).db (base l)))
    (prfStash : HardAtPolynomialSize (fun l =>
      PRFHard (labels l).kKeys (labels l).sTables (M l).stash (base l)))
    (prfPad : HardAtPolynomialSize (fun l =>
      PRFHard (labels l).pKeys (labels l).pTables (M l).pad (base l)))
    (range : NegligibleRate (fun l => SecurityTheorem.birthday (M l).toParameters)) :
    PaperPrivacy.Secure (setting M (.data side) C)
      (programs (setting M (.data side) C) (fun l => Known (M l).Seed × DataFull (M l)) base
        (fun l => DataSimCoins (M l)) (fun l => dataSimEnum (sp l) (ms l)))
      (fun l q => actual (sp l) (kv l) (.data side) q (C l)) := by
  refine data_private M side C base v vpoly (fun l ks => (cat l).gates ks)
    (fun l => (cat l).output.publicTags) sp kv ms labels genT genW slots prg dpfT dpfW prfDb
    prfStash prfPad range ?_
  obtain ⟨R, h⟩ := dataSim_computable
  let seed (l : Nat) : (M l).Seed := (sp l).seeds.tapes.get ⟨0, (sp l).seeds.positive⟩
  exact ⟨fun l => R.eval (v l), R.polynomial v vpoly, fun l => h (M l) side (base l) (v l) (seed l)
    ((cat l).gates _) ((cat l).sim _) ((cat l).uniform _) (cat l).output⟩

open EpochBound (NegligibleRate) in
/-- **Privacy against a corrupt shuffler.** The same statement for the
    shuffler, with the simulator `dealerSim`. -/
theorem shuffler_private (M : Nat → Model) (C : ∀ l, Fin (M l).m → Bool)
    (base : Nat → Basis) (v : Nat → Nat → Nat) (vpoly : ∀ i, Polynomial (fun l => v l i))
    (cat : ∀ l, Catalogue (base l) (v l) (M l))
    (sp : ∀ l, Sampling (M l)) (kv : ∀ l, KeyValue (M l)) (ms : ∀ l, DealerSpaces (M l))
    (labels : ∀ l, Labels (M l))
    (genT : ∀ l, NonemptyEnumeration (M l).tagDPF.Coins)
    (genW : ∀ l, NonemptyEnumeration (M l).wordDPF.Coins)
    (slots : ∃ a z : Nat, ∀ l, (M l).m ≤ a*(l+1)^z)
    (prg : HardAtPolynomialSize (fun l => PRGHard (sp l).seeds (ms l).streams
      (PackedSeeds.dealerExpansion (M l).expand) (base l)))
    (dpfT : HardAtPolynomialSize (fun l size eps => ∀ sd,
      DPFHard (M l).tagDPF sd (genT l) (base l) size eps))
    (dpfW : HardAtPolynomialSize (fun l size eps => ∀ sd,
      DPFHard (M l).wordDPF sd (genW l) (base l) size eps))
    (prfDb : HardAtPolynomialSize (fun l =>
      PRFHard (labels l).dKeys (labels l).dTables (M l).db (base l)))
    (prfStash : HardAtPolynomialSize (fun l =>
      PRFHard (labels l).kKeys (labels l).sTables (M l).stash (base l)))
    (prfPad : HardAtPolynomialSize (fun l =>
      PRFHard (labels l).pKeys (labels l).pTables (M l).pad (base l)))
    (range : NegligibleRate (fun l => SecurityTheorem.birthday (M l).toParameters)) :
    PaperPrivacy.Secure (setting M .dealer C)
      (programs (setting M .dealer C) (fun l => Known (M l).Seed × DealerFull (M l)) base
        (fun l => DealerSimCoins (M l)) (fun l => dealerSimEnum (sp l) (ms l)))
      (fun l q => actual (sp l) (kv l) .dealer q (C l)) := by
  refine dealer_private M C base v vpoly (fun l ks => (cat l).gates ks)
    (fun l => (cat l).output.dbKey) (fun l => (cat l).output.layout) sp kv ms labels genT genW
    slots prg dpfT dpfW prfDb prfStash prfPad range ?_
  obtain ⟨R, h⟩ := dealerSim_computable
  let seed (l : Nat) : (M l).Seed := (sp l).seeds.tapes.get ⟨0, (sp l).seeds.positive⟩
  exact ⟨fun l => R.eval (v l), R.polynomial v vpoly, fun l => h (M l) (base l) (v l) (seed l)
    ((cat l).gates _) ((cat l).sim _) ((cat l).uniform _) (cat l).output⟩

open EpochBound (NegligibleRate) in
/-- **Correctness.** A label collision among the keys has negligible
    probability. On every other key, `output_correct` shows that each client
    reconstructs the requested block, whatever the coins and seeds. -/
theorem collisions_negligible (M : Nat → Model) (base : Nat → Basis) (v : Nat → Nat → Nat)
    (vpoly : ∀ i, Polynomial (fun l => v l i))
    (gates : ∀ l ks, Gates (base l) (v l) ((M l).params ks))
    (sp : ∀ l, Sampling (M l)) (kv : ∀ l, KeyValue (M l)) (ms : ∀ l, DataSpaces (M l))
    (labels : ∀ l, Labels (M l))
    (prfDb : HardAtPolynomialSize (fun l =>
      PRFHard (labels l).dKeys (labels l).dTables (M l).db (base l)))
    (prfStash : HardAtPolynomialSize (fun l =>
      PRFHard (labels l).kKeys (labels l).sTables (M l).stash (base l)))
    (prfPad : HardAtPolynomialSize (fun l =>
      PRFHard (labels l).pKeys (labels l).pTables (M l).pad (base l)))
    (range : NegligibleRate (fun l => SecurityTheorem.birthday (M l).toParameters)) :
    NegligibleRate (fun l => TagSetup.badProbability (sp l).keys
      (fun k => BlockStore.dataBad (M l).db (M l).stash (M l).pad (dataKeyIso.toFun k))) := by
  let seed (l : Nat) : (M l).Seed := (sp l).seeds.tapes.get ⟨0, (sp l).seeds.positive⟩
  let ks (l : Nat) : Known (M l).Seed := ⟨seed l, seed l⟩
  let cfg (l : Nat) : Parameters := (M l).params (ks l)
  let inst (l : Nat) : Instantiation (cfg l) (.data .first) :=
    dataInst .first (sp l) (kv l) (ks l) (ms l)
  have collisions : NegligibleRate (fun l => collisionTest (cfg l) (.data .first) (inst l)) := by
    obtain ⟨Rc, hc⟩ := collision_cost
    exact collision_negligible cfg (.data .first) inst base (fun l => (labels l).spaces (ks l))
      prfDb prfStash prfPad ⟨fun l => Rc.eval (v l), Rc.polynomial v vpoly,
        fun l => hc (cfg l) (base l) (v l) (gates l (ks l)) ((labels l).spaces (ks l)) (.data .first)⟩
  exact EpochBound.negligible_transfer _ _ _
    (fun l => data_bad_le .first (sp l) (kv l) (ms l) (ks l)) collisions range

end Shark.Protocol
