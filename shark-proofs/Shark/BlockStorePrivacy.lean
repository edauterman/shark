import Shark.Experiment
import Shark.PaperPrivacy
import Shark.CircuitSecurity

/-! Appendix A's privacy statement for the execution in `Protocol`.

    `PaperPrivacy.Secure` asks for one efficient simulator, fixed before the
    request sequence, whose output no efficient observer tells from the joint
    view of the corrupt server and the colluding clients. Here the real view
    is `Protocol.actual`, programs are circuit families over a basis, and the
    simulator's circuit takes the disclosed indices as an input.

    The proof fixes the corrupt server's two seeds (and, for the shuffler,
    the shares it deals) at their worst values for the observer, applies the
    modeled epoch theorem there, and pays the label-collision probability for
    replacing the execution by the model. -/
namespace Shark.Protocol
open StashDPF (Tag Word)
open EndToEnd
open SecurityTheorem (Role)
open PrimitiveCalls (Law)
open ConcreteSecurity (bit)
open Channels (Known)
open Circuits
open EpochBound (NegligibleRate)

/-! ### Constant wires cost nothing to replay -/
section Replay
variable (x : Parameters)

private def idealStep (gw : x.GoldWire) (tw : x.PacketWire) :
    PrimitiveBoundary.Site x.m → PrimitiveBoundary.Wire x.m x.GoldWire x.PacketWire
  | .gold j => .gold j gw
  | .packet i j => .packet i j tw

private def idealDecode (gw : x.GoldWire) (tw : x.PacketWire) :
    List (PrimitiveBoundary.Site x.m) → Wire x → List x.Coin → Wire x
  | j :: rest, h, _ :: cs => idealDecode gw tw rest (idealStep x gw tw j :: h) cs
  | _, h, _ => h.reverse

private theorem decode_ideal (gw : x.GoldWire) (tw : x.PacketWire) (c : x.Coin)
    (v : PrimitiveBoundary.Ports x.m x.k x.p (Width x) x.Header)
    (sites : List (PrimitiveBoundary.Site x.m)) (h : Wire x) (cs : List x.Coin) :
    PrimitiveBoundary.decodeSites (idealSim x gw tw c) v sites h cs = idealDecode x gw tw sites h cs := by
  induction sites generalizing h cs with
  | nil => cases cs <;> rfl
  | cons j rest ih =>
    cases cs with
    | nil => rfl
    | cons c' cs =>
      have step : PrimitiveBoundary.simStep (idealSim x gw tw c) v h j c' = idealStep x gw tw j := by
        cases j <;> rfl
      simp only [PrimitiveBoundary.decodeSites, idealDecode, step, ih]

/-- In the hybrid model the wire replay is a constant, so it is free. -/
theorem replays_ideal {r : Role} (base : Basis) (e : Instantiation x r) (gw : x.GoldWire)
    (tw : x.PacketWire) (c : x.Coin) (he : e.sim = idealSim x gw tw c) : Replays x r base e 0 := by
  intro cs
  refine ⟨.pair .id (.const (idealDecode x gw tw (PrimitiveBoundary.schedule x.m) [] cs)), ?_,
    Nat.le_refl _⟩
  funext view
  simp only [Circuit.eval, observed, PrimitiveBoundary.decode, he, decode_ideal]

end Replay

/-! ### Programs -/

/-- Simulators and observers as circuit families over `base`. A simulator's
    circuit takes the disclosed indices and its uniform coins. An observer's
    circuit takes the view. Efficient means polynomial size. -/
def programs (c : PaperPrivacy.Setting) (View : Nat → Type) (base : Nat → Basis)
    (R : Nat → Type) (coins : ∀ l, NonemptyEnumeration (R l))
    [∀ l, Shape (View l)] [∀ l, Shape (R l)] : PaperPrivacy.Programs c View where
  Simulator := (l : Nat) → PaperPrivacy.Disclosed c l × R l → View l
  Observer := (l : Nat) → View l → Bool
  simulatorPPT S := ∃ s, Polynomial s ∧ ∀ l, Computable (base l) (s l) (S l)
  observerPPT D := ∃ s, Polynomial s ∧ ∀ l, Computable (base l) (s l) (D l)
  runSimulator S l leak := (Law.uniform (coins l)).map fun r => S l (leak, r)
  runObserver D l v := Law.point (D l v)

theorem acceptance_point (views : Law V) (D : V → Bool) :
    PaperPrivacy.acceptance views (fun v => Law.point (D v)) = views.mean fun v => bit (D v) := by
  simp only [PaperPrivacy.acceptance, Law.mean_point]
  rfl

/-- The public setting: the blocks, the request count, the corrupt server
    and the corrupt request slots. -/
def setting (M : Nat → Model) (role : Role) (C : ∀ l, Fin (M l).m → Bool) :
    PaperPrivacy.Setting where
  blocks l := (M l).n
  slots l := (M l).m
  width l := PackedFrames.packedWidth (M l).w (M l).d
  database l i := PackedFrames.packWords ((M l).store.database i) (fun j => (M l).words j i)
  role := shareRole role
  corrupt := C

/-! ### Sample-space bookkeeping -/

theorem badProbability_enumerate (e : NonemptyEnumeration A) (f : Iso A B) (bad : B → Bool) :
    TagSetup.badProbability (PackedSecurity.enumerate e f) bad =
      TagSetup.badProbability e (fun a => bad (f.toFun a)) := by
  simp only [TagSetup.badProbability, PackedSecurity.enumerate, List.countP_map, List.length_map]
  rfl

theorem badProbability_nonneg (e : NonemptyEnumeration A) (bad : A → Bool) :
    0 ≤ TagSetup.badProbability e bad := by
  have h := (mean_unit (Law.uniform e) (fun a => bit (bad a)) (fun a => bit_unit _)).1
  rw [Circuits.mean_bit] at h
  exact h

theorem negligible_zero : NegligibleRate (fun _ => (0 : Rat)) := by
  intro d c
  exact ⟨0, fun k _ => by simp only [Rat.zero_mul]; decide⟩

theorem negligible_add (f g : Nat → Rat) (hf : NegligibleRate f) (hg : NegligibleRate g) :
    NegligibleRate (fun l => f l + g l) :=
  EpochBound.negligible_transfer _ f g (fun _ => Rat.le_refl) hf hg

theorem abs_triangle (a b c : Rat) : (a - c).abs ≤ (a - b).abs + (b - c).abs := by
  unfold Rat.abs
  split <;> split <;> split <;> grind only

/-- The sample spaces of the three label functions, their ranges and the
    shuffle, for the single-key hardness assumptions. -/
structure Labels (M : Model) where
  dKeys : NonemptyEnumeration M.D
  kKeys : NonemptyEnumeration M.K
  pKeys : NonemptyEnumeration M.P
  dTables : NonemptyEnumeration (Tags.Table M.n M.m M.G)
  sTables : NonemptyEnumeration (Fin M.n → M.G)
  pTables : NonemptyEnumeration (Fin M.m → M.G)
  layouts : NonemptyEnumeration (Layout M.n M.m)

def Labels.spaces {M : Model} (L : Labels M) (ks : Known M.Seed) : LabelSpaces (M.params ks) :=
  ⟨L.dKeys, L.kKeys, L.pKeys, L.dTables, L.sTables, L.pTables, L.layouts⟩

/-! ### A data server -/
section DataPrivacy
variable {M : Model} (side : Beaver.Side)

/-- A data server's simulator coins: its two seeds, uniform label tables and
    the tape of the model's simulator. -/
abbrev DataSimCoins (M : Model) : Type :=
  (M.Seed × M.Seed) ×
    (TagSetup.DataTape M.n M.m M.G × PackedSeedBound.DataNorm M.tagDPF M.wordDPF M.n M.m M.k M.d)

/-- The simulator for a corrupt data server. It draws the server's two seeds,
    runs the model's simulator with them on the disclosed indices, and
    outputs what a data server holds. -/
def dataSim (leak : Leakage M.n M.m) (r : DataSimCoins M) : Known M.Seed × DataFull M :=
  (⟨r.1.1, r.1.2⟩, forgetData (x := M.params ⟨r.1.1, r.1.2⟩) side
    (simCore (M.params ⟨r.1.1, r.1.2⟩) (.data side) leak r.2.1 r.2.2))

def dataSimEnum (sp : Sampling M) (ms : DataSpaces M) : NonemptyEnumeration (DataSimCoins M) :=
  Uniform.prod (Uniform.prod sp.seeds sp.seeds) (Uniform.prod ms.random ms.norm)

variable (sp : Sampling M) (kv : KeyValue M) (ms : DataSpaces M)

/-- With the two seeds fixed, the modeled ideal game is the simulator's
    output law under the observer. -/
theorem data_ideal (ks : Known M.Seed) (D : Known M.Seed × DataFull M → Bool)
    (q : Trace M.n M.m) (C : Fin M.m → Bool) :
    idealProbability (M.params ks) (.data side) (dataInst side sp kv ks ms)
        (dataTrial side sp kv ks ms D q C)
        (simulate (M.params ks) (.data side) (dataInst side sp kv ks ms).sim) =
      (Law.uniform ms.random).mean fun table => (Law.uniform ms.norm).mean fun tape =>
        bit (D (dataSim side (disclose C q) ((ks.prev, ks.next), (table, tape)))) := by
  rw [idealProbability_ideal (M.params ks) (dataInst side sp kv ks ms)
    (dataTrial side sp kv ks ms D q C) () () () rfl]
  change (Law.uniform (PackedSecurity.enumerate ms.norm (unitIso _))).mean (fun u =>
    (Law.uniform ms.random).mean fun table =>
      bit (D (ks, forgetData side (simCore (M.params ks) (.data side) (disclose C q) table u.1)))) = _
  rw [Uniform.mean_enumerate, ConcreteSecurity.mean_swap]
  rfl

/-- For some value of the server's two seeds, the observer's advantage is at
    most the label-collision weight plus its advantage in the model. -/
theorem data_finite (D : Known M.Seed × DataFull M → Bool) (q : Trace M.n M.m)
    (C : Fin M.m → Bool) : ∃ ks : Known M.Seed,
    ((actual sp kv (.data side) q C).mean (fun v => bit (D v)) -
      ((Law.uniform (dataSimEnum sp ms)).map fun r => dataSim side (disclose C q) r).mean
        (fun v => bit (D v))).abs ≤
      TagSetup.badProbability sp.keys
          (fun k => BlockStore.dataBad M.db M.stash M.pad (dataKeyIso.toFun k)) +
        (realProbability (M.params ks) (.data side) (dataInst side sp kv ks ms)
            (dataTrial side sp kv ks ms D q C) -
          idealProbability (M.params ks) (.data side) (dataInst side sp kv ks ms)
            (dataTrial side sp kv ks ms D q C)
            (simulate (M.params ks) (.data side) (dataInst side sp kv ks ms).sim)).abs := by
  let real (p : M.Seed × M.Seed) := actualAt sp kv (.data side) q C ⟨p.1, p.2⟩ (fun v => bit (D v))
  let ideal (p : M.Seed × M.Seed) := idealProbability (M.params ⟨p.1, p.2⟩) (.data side)
    (dataInst side sp kv ⟨p.1, p.2⟩ ms) (dataTrial side sp kv ⟨p.1, p.2⟩ ms D q C)
    (simulate (M.params ⟨p.1, p.2⟩) (.data side) (dataInst side sp kv ⟨p.1, p.2⟩ ms).sim)
  have left : (actual sp kv (.data side) q C).mean (fun v => bit (D v)) =
      (Law.uniform (Uniform.prod sp.seeds sp.seeds)).mean real := by
    rw [actual_mean, Uniform.mean_prod]
  have right : ((Law.uniform (dataSimEnum sp ms)).map fun r => dataSim side (disclose C q) r).mean
      (fun v => bit (D v)) = (Law.uniform (Uniform.prod sp.seeds sp.seeds)).mean ideal := by
    rw [PrimitiveBoundary.mean_map, dataSimEnum, Uniform.mean_prod]
    apply congrArg
    funext p
    rw [Uniform.mean_prod]
    exact (data_ideal side sp kv ms ⟨p.1, p.2⟩ D q C).symm
  obtain ⟨p, gap⟩ := Uniform.mean_gap (Uniform.prod sp.seeds sp.seeds) real ideal
  refine ⟨⟨p.1, p.2⟩, ?_⟩
  rw [left, right]
  refine Rat.le_trans gap (Rat.le_trans (abs_triangle _ (realProbability (M.params ⟨p.1, p.2⟩)
    (.data side) (dataInst side sp kv ⟨p.1, p.2⟩ ms) (dataTrial side sp kv ⟨p.1, p.2⟩ ms D q C)) _) ?_)
  exact Rat.add_le_add_right.mpr (data_bridge side sp kv ⟨p.1, p.2⟩ ms D q C)

/-- The colliding keys' weight is at most the collision test's advantage
    plus the birthday term. -/
theorem data_bad_le (ks : Known M.Seed) :
    TagSetup.badProbability sp.keys
        (fun k => BlockStore.dataBad M.db M.stash M.pad (dataKeyIso.toFun k)) ≤
      collisionTest (M.params ks) (.data side) (dataInst side sp kv ks ms) +
        SecurityTheorem.birthday M.toParameters := by
  have keyed := KeyCollisions.keyed_tables (PackedSecurity.enumerate sp.keys dataKeyIso) ms.random
    M.alphabet (TagSetup.dataKeys M.db M.stash M.pad)
  rw [badProbability_enumerate] at keyed
  have rate : 0 ≤ TagSetup.birthdayRate (M.n + M.m) M.alphabet.tapes.length :=
    Rat.le_trans (badProbability_nonneg ms.random _) (TagSetup.data_stash_collision ms.random M.alphabet)
  have step : 2 * TagSetup.birthdayRate (M.n + M.m) M.alphabet.tapes.length ≤
      3 * TagSetup.birthdayRate (M.n + M.m) M.alphabet.tapes.length := by grind only
  exact Rat.le_trans keyed (Rat.add_le_add_left.mpr step)

/-- An observer's circuit on a data server's view gives the trial's test,
    at the cost of one more read: that of the public tag column. -/
theorem data_test_size (base : Basis) (ks : Known M.Seed) (D : Known M.Seed × DataFull M → Bool)
    (q : Trace M.n M.m) (C : Fin M.m → Bool) (s c : Nat) (hD : Computable base s D)
    (read : base.Has (fun t : TagSetup.DataView M.n M.m M.G => t.publicTags) c) :
    TestSize (M.params ks) (.data side) base (dataTrial side sp kv ks ms D q C) (s + c) := by
  intro a
  obtain ⟨Dc, eD, sD⟩ := hD
  obtain ⟨g, eg, cg⟩ := read
  refine ⟨.comp (.pair (.const ks) (.comp .fst (.pair (.pair (.comp (.comp .fst .fst) (.gate g))
    (.pair (.comp (.comp .fst .snd) .fst) (.comp (.comp .fst .snd) .snd))) .snd))) Dc, ?_, ?_⟩
  · funext vw
    simp only [Circuit.eval, eD, eg]
    rfl
  · simp only [Circuit.size]
    omega

end DataPrivacy

/-! ### The statement for a corrupt data server -/

/-- Appendix A's privacy for a corrupt data server and any set of colluding
    request slots, for the execution in `Protocol`, in the hybrid model.

    The simulator `dataSim` is fixed before the requests. Its circuit takes
    the disclosed indices as input (`simCost`). Observers are polynomial-size
    circuit families over `base` on the server's complete view. The
    assumptions are hardness of the seed expansion, the three label functions
    and the two point-function schemes against polynomial-size circuits over
    `base`, the gate catalogue `Gates`, a unit-cost read of the public tag column,
    polynomial dimensions, and a negligible birthday term. -/
theorem data_private (M : Nat → Model) (side : Beaver.Side) (C : ∀ l, Fin (M l).m → Bool)
    (base : Nat → Basis) (v : Nat → Nat → Nat) (vpoly : ∀ i, Polynomial (fun l => v l i))
    (gates : ∀ l ks, Gates (base l) (v l) ((M l).params ks))
    (read : ∀ l, (base l).Has
      (fun t : TagSetup.DataView (M l).n (M l).m (M l).G => t.publicTags) (v l 0))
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
    (range : NegligibleRate (fun l => SecurityTheorem.birthday (M l).toParameters))
    (simCost : ∃ s, Polynomial s ∧ ∀ l, Computable (base l) (s l)
      (fun inp : Leakage (M l).n (M l).m × DataSimCoins (M l) => dataSim side inp.1 inp.2)) :
    PaperPrivacy.Secure (setting M (.data side) C)
      (programs (setting M (.data side) C) (fun l => Known (M l).Seed × DataFull (M l)) base
        (fun l => DataSimCoins (M l)) (fun l => dataSimEnum (sp l) (ms l)))
      (fun l q => actual (sp l) (kv l) (.data side) q (C l)) := by
  refine ⟨fun l inp => dataSim side inp.1 inp.2, simCost, fun q D ⟨s, ps, hs⟩ => ?_⟩
  have fin (l : Nat) := data_finite side (sp l) (kv l) (ms l) (D l) (q l) (C l)
  let ks (l : Nat) : Known (M l).Seed := Classical.choose (fin l)
  have bound (l : Nat) := Classical.choose_spec (fin l)
  let cfg (l : Nat) : Parameters := (M l).params (ks l)
  let inst (l : Nat) : Instantiation (cfg l) (.data side) :=
    dataInst side (sp l) (kv l) (ks l) (ms l)
  let t (l : Nat) : Trial (cfg l) (.data side) :=
    dataTrial side (sp l) (kv l) (ks l) (ms l) (D l) (q l) (C l)
  have keeps (l : Nat) : KeepsRunning (cfg l) (.data side) (inst l) (t l) :=
    dataTrial_keeps side (sp l) (kv l) (ks l) (ms l) (D l) (q l) (C l)
  have epoch : EpochPrivacy cfg (.data side) inst base :=
    packed_epoch_security_replays cfg (.data side) inst base v vpoly (fun l => gates l (ks l))
      ⟨fun _ => 0, Polynomial.const 0,
        fun l => replays_ideal (cfg l) (base l) (inst l) () () () rfl⟩
      (fun l => (labels l).spaces (ks l)) genT genW slots (fun _ => Rat.le_refl) negligible_zero
      (fun _ => Rat.le_refl) negligible_zero prg dpfT dpfW prfDb prfStash prfPad range
  have efficient : Efficient cfg (.data side) base t :=
    ⟨fun l => s l + v l 0, ps.add (vpoly 0),
      fun l => data_test_size side (sp l) (kv l) (ms l) (base l) (ks l) (D l) (q l) (C l)
        (s l) (v l 0) (hs l) (read l)⟩
  have badCost : BadRunCost cfg (.data side) base inst t := by
    obtain ⟨R, h⟩ := badRunSize_keepRunning
    exact ⟨fun l => R.eval (v l), R.polynomial v vpoly,
      fun l => h (cfg l) (base l) (v l) (gates l (ks l)) (.data side) (inst l) (t l) (keeps l)⟩
  have wellFormed (l : Nat) : WellFormed (cfg l) (.data side) (inst l) (t l) :=
    wellFormed_keepRunning (idealInst_unrestricted _ _ _ _ _ _ _ _) (keeps l)
  have loss := epoch t efficient badCost wellFormed
  have collisions : NegligibleRate (fun l => collisionTest (cfg l) (.data side) (inst l)) := by
    obtain ⟨Rc, hc⟩ := collision_cost
    exact collision_negligible cfg (.data side) inst base (fun l => (labels l).spaces (ks l))
      prfDb prfStash prfPad ⟨fun l => Rc.eval (v l), Rc.polynomial v vpoly,
        fun l => hc (cfg l) (base l) (v l) (gates l (ks l)) ((labels l).spaces (ks l)) (.data side)⟩
  have bad : NegligibleRate (fun l => TagSetup.badProbability (sp l).keys
      (fun k => BlockStore.dataBad (M l).db (M l).stash (M l).pad (dataKeyIso.toFun k))) :=
    EpochBound.negligible_transfer _ _ _
      (fun l => data_bad_le side (sp l) (kv l) (ms l) (ks l)) collisions range
  refine EpochBound.negligible_transfer _ _ _ (fun l => ?_) bad loss
  have b := bound l
  simp only [programs, acceptance_point]
  exact b

/-! ### The shuffler -/
section DealerPrivacy
variable {M : Model}

/-- The shuffler's simulator coins: its two seeds, the shares it deals at
    `Refresh`, uniform label tables and the tape of the model's simulator. -/
abbrev DealerSimCoins (M : Model) : Type :=
  (M.Seed × M.Seed) × (Shares M ×
    (TagSetup.DealerTape M.n M.m M.G M.D × PackedConcrete.DealerTape M.tagDPF M.wordDPF M.n M.m M.k M.d))

/-- The simulator for a corrupt shuffler. It draws the shuffler's two seeds
    and the shares it deals, runs the model's simulator on the disclosed
    indices, and outputs what the shuffler holds. -/
def dealerSim (leak : Leakage M.n M.m) (r : DealerSimCoins M) : Known M.Seed × DealerFull M :=
  (⟨r.1.1, r.1.2⟩, ((r.2.1.key.1, r.2.1.blocks, r.2.1.dbDummy),
    forgetDealer (x := M.params ⟨r.1.1, r.1.2⟩)
      (simCore (M.params ⟨r.1.1, r.1.2⟩) .dealer leak r.2.2.1 r.2.2.2)))

def dealerSimEnum (sp : Sampling M) (ms : DealerSpaces M) : NonemptyEnumeration (DealerSimCoins M) :=
  Uniform.prod (Uniform.prod sp.seeds sp.seeds)
    (Uniform.prod sp.shares (Uniform.prod ms.random ms.norm))

variable (sp : Sampling M) (kv : KeyValue M) (ms : DealerSpaces M)

theorem dealer_ideal (ks : Known M.Seed) (sh : Shares M)
    (D : Known M.Seed × DealerFull M → Bool) (q : Trace M.n M.m) (C : Fin M.m → Bool) :
    idealProbability (M.params ks) .dealer (dealerInst sp kv ks ms sh)
        (dealerTrial sp kv ks sh D q C)
        (simulate (M.params ks) .dealer (dealerInst sp kv ks ms sh).sim) =
      (Law.uniform ms.random).mean fun table => (Law.uniform ms.norm).mean fun tape =>
        bit (D (dealerSim (disclose C q) ((ks.prev, ks.next), (sh, (table, tape))))) := by
  rw [idealProbability_ideal (M.params ks) (dealerInst sp kv ks ms sh)
    (dealerTrial sp kv ks sh D q C) () () () rfl]
  change (Law.uniform (PackedSecurity.enumerate (Uniform.prod sp.rest (junkEnum M))
      ((dealerOwnIso (x := M.params ks)).trans (unitIso _)))).mean (fun u =>
    (Law.uniform ms.random).mean fun table =>
      bit (D (ks, ((sh.key.1, sh.blocks, sh.dbDummy),
        forgetDealer (simCore (M.params ks) .dealer (disclose C q) table u.1))))) = _
  rw [Uniform.mean_enumerate]
  have relist := Uniform.mean_iso (Uniform.prod sp.rest (junkEnum M)) ms.norm
    (dealerOwnIso (x := M.params ks)) (fun tape => (Law.uniform ms.random).mean fun table =>
      bit (D (ks, ((sh.key.1, sh.blocks, sh.dbDummy),
        forgetDealer (simCore (M.params ks) .dealer (disclose C q) table tape)))))
  refine Eq.trans relist ?_
  rw [ConcreteSecurity.mean_swap]
  rfl

/-- For some value of the shuffler's two seeds and of the shares it deals,
    the observer's advantage is at most the label-collision weight plus its
    advantage in the model. -/
theorem dealer_finite (D : Known M.Seed × DealerFull M → Bool) (q : Trace M.n M.m)
    (C : Fin M.m → Bool) : ∃ (ks : Known M.Seed) (sh : Shares M),
    ((actual sp kv .dealer q C).mean (fun v => bit (D v)) -
      ((Law.uniform (dealerSimEnum sp ms)).map fun r => dealerSim (disclose C q) r).mean
        (fun v => bit (D v))).abs ≤
      TagSetup.badProbability sp.keys
          (fun k => BlockStore.dealerBad M.db M.stash M.pad (dealerKeyIso.toFun k)) +
        (realProbability (M.params ks) .dealer (dealerInst sp kv ks ms sh)
            (dealerTrial sp kv ks sh D q C) -
          idealProbability (M.params ks) .dealer (dealerInst sp kv ks ms sh)
            (dealerTrial sp kv ks sh D q C)
            (simulate (M.params ks) .dealer (dealerInst sp kv ks ms sh).sim)).abs := by
  let space := Uniform.prod (Uniform.prod sp.seeds sp.seeds) sp.shares
  let real (p : (M.Seed × M.Seed) × Shares M) :=
    (Law.uniform sp.seeds).mean fun z => (Law.uniform sp.keys).mean fun k =>
      (Law.uniform sp.rest).mean fun rest =>
        bit (D (view kv .dealer k (seedsOf .dealer ⟨p.1.1, p.1.2⟩ z) (join p.2 rest) q C))
  let ideal (p : (M.Seed × M.Seed) × Shares M) :=
    idealProbability (M.params ⟨p.1.1, p.1.2⟩) .dealer (dealerInst sp kv ⟨p.1.1, p.1.2⟩ ms p.2)
      (dealerTrial sp kv ⟨p.1.1, p.1.2⟩ p.2 D q C)
      (simulate (M.params ⟨p.1.1, p.1.2⟩) .dealer (dealerInst sp kv ⟨p.1.1, p.1.2⟩ ms p.2).sim)
  have left : (actual sp kv .dealer q C).mean (fun v => bit (D v)) =
      (Law.uniform space).mean real := by
    rw [actual_mean, Uniform.mean_prod, Uniform.mean_prod]
    apply congrArg
    funext prev
    apply congrArg
    funext next
    exact actualAt_dealer sp kv ⟨prev, next⟩ q C _
  have right : ((Law.uniform (dealerSimEnum sp ms)).map fun r => dealerSim (disclose C q) r).mean
      (fun v => bit (D v)) = (Law.uniform space).mean ideal := by
    have expand : (Law.uniform (Uniform.prod (Uniform.prod sp.seeds sp.seeds) sp.shares)).mean ideal =
        (Law.uniform sp.seeds).mean fun prev => (Law.uniform sp.seeds).mean fun next =>
          (Law.uniform sp.shares).mean fun sh => ideal ((prev, next), sh) := by
      rw [Uniform.mean_prod, Uniform.mean_prod]
    refine Eq.trans ?_ expand.symm
    rw [PrimitiveBoundary.mean_map, dealerSimEnum]
    simp only [Uniform.mean_prod]
    apply congrArg
    funext prev
    apply congrArg
    funext next
    apply congrArg
    funext sh
    exact (dealer_ideal sp kv ms ⟨prev, next⟩ sh D q C).symm
  obtain ⟨p, gap⟩ := Uniform.mean_gap space real ideal
  refine ⟨⟨p.1.1, p.1.2⟩, p.2, ?_⟩
  rw [left, right]
  refine Rat.le_trans gap (Rat.le_trans (abs_triangle _ (realProbability (M.params ⟨p.1.1, p.1.2⟩)
    .dealer (dealerInst sp kv ⟨p.1.1, p.1.2⟩ ms p.2) (dealerTrial sp kv ⟨p.1.1, p.1.2⟩ p.2 D q C)) _) ?_)
  exact Rat.add_le_add_right.mpr (dealer_bridge sp kv ⟨p.1.1, p.1.2⟩ ms p.2 D q C)

theorem dealer_bad_le (ks : Known M.Seed) (sh : Shares M) :
    TagSetup.badProbability sp.keys
        (fun k => BlockStore.dealerBad M.db M.stash M.pad (dealerKeyIso.toFun k)) ≤
      collisionTest (M.params ks) .dealer (dealerInst sp kv ks ms sh) +
        SecurityTheorem.birthday M.toParameters := by
  have keyed := KeyCollisions.keyed_tables (PackedSecurity.enumerate sp.keys dealerKeyIso)
    ms.collisionTables M.alphabet (BlockStore.dealerTables M.db M.stash M.pad)
  rw [badProbability_enumerate] at keyed
  have rate : 0 ≤ TagSetup.birthdayRate (M.n + M.m) M.alphabet.tapes.length :=
    Rat.le_trans (badProbability_nonneg ms.collisionTables _)
      (TagSetup.data_stash_collision ms.collisionTables M.alphabet)
  have step : 2 * TagSetup.birthdayRate (M.n + M.m) M.alphabet.tapes.length ≤
      3 * TagSetup.birthdayRate (M.n + M.m) M.alphabet.tapes.length := by grind only
  exact Rat.le_trans keyed (Rat.add_le_add_left.mpr step)

/-- An observer's circuit on the shuffler's view gives the trial's test, at
    the cost of two more reads: the shuffler's key and its shuffle. -/
theorem dealer_test_size (base : Basis) (ks : Known M.Seed) (sh : Shares M)
    (D : Known M.Seed × DealerFull M → Bool) (q : Trace M.n M.m) (C : Fin M.m → Bool) (s c : Nat)
    (hD : Computable base s D)
    (readKey : base.Has (fun t : TagSetup.DealerView M.n M.m M.G M.D => t.dbKey) c)
    (readLayout : base.Has (fun t : TagSetup.DealerView M.n M.m M.G M.D => t.layout) c) :
    TestSize (M.params ks) .dealer base (dealerTrial sp kv ks sh D q C) (s + (c + c)) := by
  intro a
  obtain ⟨Dc, eD, sD⟩ := hD
  obtain ⟨g, eg, cg⟩ := readKey
  obtain ⟨h, eh, ch⟩ := readLayout
  refine ⟨.comp (.pair (.const ks) (.pair (.const (sh.key.1, sh.blocks, sh.dbDummy))
    (.comp .fst (.pair (.pair (.comp (.comp .fst .fst) (.gate g))
      (.pair (.comp (.comp .fst .fst) (.gate h)) (.comp .fst .snd))) .snd)))) Dc, ?_, ?_⟩
  · funext vw
    simp only [Circuit.eval, eD, eg, eh]
    rfl
  · simp only [Circuit.size]
    omega

end DealerPrivacy

/-- Appendix A's privacy for a corrupt shuffler and any set of colluding
    request slots, for the execution in `Protocol`, in the hybrid model.
    The assumptions are those of `data_private`, with unit-cost reads of the
    shuffler's own key and shuffle in place of the public tag column. -/
theorem dealer_private (M : Nat → Model) (C : ∀ l, Fin (M l).m → Bool)
    (base : Nat → Basis) (v : Nat → Nat → Nat) (vpoly : ∀ i, Polynomial (fun l => v l i))
    (gates : ∀ l ks, Gates (base l) (v l) ((M l).params ks))
    (readKey : ∀ l, (base l).Has
      (fun t : TagSetup.DealerView (M l).n (M l).m (M l).G (M l).D => t.dbKey) (v l 0))
    (readLayout : ∀ l, (base l).Has
      (fun t : TagSetup.DealerView (M l).n (M l).m (M l).G (M l).D => t.layout) (v l 0))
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
    (range : NegligibleRate (fun l => SecurityTheorem.birthday (M l).toParameters))
    (simCost : ∃ s, Polynomial s ∧ ∀ l, Computable (base l) (s l)
      (fun inp : Leakage (M l).n (M l).m × DealerSimCoins (M l) => dealerSim inp.1 inp.2)) :
    PaperPrivacy.Secure (setting M .dealer C)
      (programs (setting M .dealer C) (fun l => Known (M l).Seed × DealerFull (M l)) base
        (fun l => DealerSimCoins (M l)) (fun l => dealerSimEnum (sp l) (ms l)))
      (fun l q => actual (sp l) (kv l) .dealer q (C l)) := by
  refine ⟨fun l inp => dealerSim inp.1 inp.2, simCost, fun q D ⟨s, ps, hs⟩ => ?_⟩
  have fin (l : Nat) := dealer_finite (sp l) (kv l) (ms l) (D l) (q l) (C l)
  let ks (l : Nat) : Known (M l).Seed := Classical.choose (fin l)
  let sh (l : Nat) : Shares (M l) := Classical.choose (Classical.choose_spec (fin l))
  have bound (l : Nat) := Classical.choose_spec (Classical.choose_spec (fin l))
  let cfg (l : Nat) : Parameters := (M l).params (ks l)
  let inst (l : Nat) : Instantiation (cfg l) .dealer := dealerInst (sp l) (kv l) (ks l) (ms l) (sh l)
  let t (l : Nat) : Trial (cfg l) .dealer :=
    dealerTrial (sp l) (kv l) (ks l) (sh l) (D l) (q l) (C l)
  have keeps (l : Nat) : KeepsRunning (cfg l) .dealer (inst l) (t l) :=
    dealerTrial_keeps (sp l) (kv l) (ks l) (ms l) (sh l) (D l) (q l) (C l)
  have epoch : EpochPrivacy cfg .dealer inst base :=
    packed_epoch_security_replays cfg .dealer inst base v vpoly (fun l => gates l (ks l))
      ⟨fun _ => 0, Polynomial.const 0,
        fun l => replays_ideal (cfg l) (base l) (inst l) () () () rfl⟩
      (fun l => (labels l).spaces (ks l)) genT genW slots (fun _ => Rat.le_refl) negligible_zero
      (fun _ => Rat.le_refl) negligible_zero prg dpfT dpfW prfDb prfStash prfPad range
  have efficient : Efficient cfg .dealer base t :=
    ⟨fun l => s l + (v l 0 + v l 0), ps.add ((vpoly 0).add (vpoly 0)),
      fun l => dealer_test_size (sp l) (kv l) (base l) (ks l) (sh l) (D l) (q l) (C l)
        (s l) (v l 0) (hs l) (readKey l) (readLayout l)⟩
  have badCost : BadRunCost cfg .dealer base inst t := by
    obtain ⟨R, h⟩ := badRunSize_keepRunning
    exact ⟨fun l => R.eval (v l), R.polynomial v vpoly,
      fun l => h (cfg l) (base l) (v l) (gates l (ks l)) .dealer (inst l) (t l) (keeps l)⟩
  have wellFormed (l : Nat) : WellFormed (cfg l) .dealer (inst l) (t l) :=
    wellFormed_keepRunning (idealInst_unrestricted _ _ _ _ _ _ _ _) (keeps l)
  have loss := epoch t efficient badCost wellFormed
  have collisions : NegligibleRate (fun l => collisionTest (cfg l) .dealer (inst l)) := by
    obtain ⟨Rc, hc⟩ := collision_cost
    exact collision_negligible cfg .dealer inst base (fun l => (labels l).spaces (ks l))
      prfDb prfStash prfPad ⟨fun l => Rc.eval (v l), Rc.polynomial v vpoly,
        fun l => hc (cfg l) (base l) (v l) (gates l (ks l)) ((labels l).spaces (ks l)) .dealer⟩
  have bad : NegligibleRate (fun l => TagSetup.badProbability (sp l).keys
      (fun k => BlockStore.dealerBad (M l).db (M l).stash (M l).pad (dealerKeyIso.toFun k))) :=
    EpochBound.negligible_transfer _ _ _
      (fun l => dealer_bad_le (sp l) (kv l) (ms l) (ks l) (sh l)) collisions range
  refine EpochBound.negligible_transfer _ _ _ (fun l => ?_) bad loss
  have b := bound l
  simp only [programs, acceptance_point]
  exact b

end Shark.Protocol
