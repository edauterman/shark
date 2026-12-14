import Shark.BitTransfer
import Shark.ChallengeCodes
import Shark.ViewFormats
import Shark.IndependentSetup

/-! # Single-interval security with nonuniform Boolean circuits

The real law samples the two servers' key shares independently. The view
is the specified faithful bit string including the colluding clients.
Only the PRF evaluation and the private authenticated channels are ideal.

`Implementation` lists representation, cost and finite-space obligations.
`Hardness` contains only ordinary Boolean challenge games. Neither assumes
the cost of a protocol reduction, security of a transcript, a simulator,
an observer translation, or a bound on the simulator's sampling error.
-/
namespace Shark.Protocol
open Nand Circuits
open SecurityTheorem (Role)
open EpochBound (NegligibleRate)

abbrev Coalition (M : Nat → Model) := ∀ l, Fin (M l).m → Bool

/-- Public instance data, including finite uniform spaces. A nonempty
    request sequence must have at least one legal block at every parameter. -/
structure Instance (M : Nat → Model) where
  legal : ∀ l, 0 < (M l).m → 0 < (M l).n
  sp : ∀ l, Sampling (M l)
  kv : ∀ l, KeyValue (M l)
  independent : ∀ l, IndependentKeys (kv l)
  data : ∀ l, DataSpaces (M l)
  dealer : ∀ l, DealerSpaces (M l)
  labels : ∀ l, Labels (M l)
  genT : ∀ l, NonemptyEnumeration (M l).tagDPF.Coins
  genW : ∀ l, NonemptyEnumeration (M l).wordDPF.Coins

variable {M : Nat → Model}

/-- Even a single parameter with slots but no blocks would make universal
    quantification over request families vacuous. Every public instance
    has a legal family, including at security parameter zero. -/
theorem Instance.has_requests (a : Instance M) :
    Nonempty (∀ l, Trace (M l).n (M l).m) :=
  ⟨fun l i => ⟨0, a.legal l (Nat.zero_lt_of_lt i.isLt)⟩⟩

noncomputable def Instance.views (a : Instance M) (r : Role) (C : Coalition M)
    (l : Nat) (q : PaperPrivacy.Requests (setting M r C) l) :=
  independentActual (a.sp l) (a.kv l) r q (C l)

abbrev Instance.Format (a : Instance M) (r : Role) (C : Coalition M) :=
  ViewCode (c := setting M r C) (wireLayout M) (a.views r C)

/-- Polynomially many distinguishing bits for each opaque field appearing
    in the view. Any injective polynomial-width code induces such a shape. -/
structure LeafCodes (M : Nat → Model) : Prop where
  labels : Compact (wireLayout M) (fun l => (M l).G)
  db : Compact (wireLayout M) (fun l => (M l).D)
  seed : Compact (wireLayout M) (fun l => (M l).Seed)
  tagKey : Compact (wireLayout M) (fun l => (M l).tagDPF.Key)
  wordKey : Compact (wireLayout M) (fun l => (M l).wordDPF.Key)
  tagCoins : Compact (wireLayout M) (fun l => (M l).tagDPF.Coins)
  wordCoins : Compact (wireLayout M) (fun l => (M l).wordDPF.Coins)

/-- Local gate costs, challenge encodings and binary unranking circuits.
    The structural wiring and the one-hot disclosure follow from the layout. -/
structure Implementation (a : Instance M) extends Challenges M where
  fields : LeafCodes M
  v : Nat → Nat → Nat
  poly : ∀ i, Polynomial (fun l => v l i)
  operations : ∀ l, Operations (M l) (v l)
  words : Polynomial (fun l => (M l).w)
  indices : Polynomial (fun l => (M l).k)
  tags : ∃ w, Polynomial w ∧ ∀ l, (M l).p + 1 ≤ 2 ^ w l
  dataCoins : RandomSource (wireLayout M) (fun l => dataSimEnum (a.sp l) (a.data l))
  dealerCoins : RandomSource (wireLayout M) (fun l => dealerSimEnum (a.sp l) (a.dealer l))

variable {a : Instance M}

/-- Security against nonuniform Boolean tests. DPF privacy is for one key
    at a time, for either evaluator and any pair of points. Each hidden-edge
    challenge contains all coordinates of the stream. Each PRF challenge
    contains a table on polynomially many public points. -/
structure Hardness (I : Implementation a) : Prop where
  prfDb : ExpansionHard (fun l => (a.labels l).dKeys) (fun l => (a.labels l).dTables)
    (fun l => (M l).db) I.db.toCode
  prfStash : ExpansionHard (fun l => (a.labels l).kKeys) (fun l => (a.labels l).sTables)
    (fun l => (M l).stash) I.stash.toCode
  prfPad : ExpansionHard (fun l => (a.labels l).pKeys) (fun l => (a.labels l).pTables)
    (fun l => (M l).pad) I.pad.toCode
  dpfT : PointHard (fun l => (M l).tagDPF) a.genT I.tagKey.toCode
  dpfW : PointHard (fun l => (M l).wordDPF) a.genW I.wordKey.toCode
  dataPRG : ∀ side, ExpansionHard (fun l => (a.sp l).seeds) (fun l => (a.data l).streams)
    (fun l => PackedSeeds.dataExpansion side (M l).expand) I.dataStream.toCode
  dealerPRG : ExpansionHard (fun l => (a.sp l).seeds) (fun l => (a.dealer l).streams)
    (fun l => PackedSeeds.dealerExpansion (M l).expand) I.dealerStream.toCode

abbrev Birthday (M : Nat → Model) :=
  NegligibleRate (fun l => SecurityTheorem.birthday (M l).toParameters)

namespace Implementation
variable (I : Implementation a)

theorem catalogue (l : Nat) : Catalogue (wireLayout M l).basis (I.v l) (M l) :=
  (I.operations l).catalogue

include I in
theorem slots : Polynomial (fun l => (M l).m) :=
  polynomial_le (I.poly 1) (fun l => (I.operations l).dimM)

include I in
theorem blocks : Polynomial (fun l => (M l).n) :=
  polynomial_le (I.poly 2) (fun l => (I.operations l).dimN)

include I in
theorem extra : Polynomial (fun l => (M l).d) :=
  polynomial_le (I.poly 3) (fun l => (I.operations l).dimD)

include I in
/-- A complete polynomial-width format exists for each joint view.
    No transcript decoder, collision-freedom or hardness is assumed. -/
theorem has_format (r : Role) (C : Coalition M) : Nonempty (a.Format r C) := by
  let e := I.fields
  have small := Small.full (M := M) I.blocks I.slots I.extra I.indices I.words I.tags
    e.seed.small e.labels.small e.db.small e.tagKey.small e.wordKey.small
    e.tagCoins.small e.wordCoins.small r
  apply small.has_format (c := setting M r C) (a.views r C)
  intro l q q' x y hx hy same
  have sep : LeafSeparation (M l) (wireLayout M l) :=
    ⟨e.labels.sep l, e.db.sep l, e.seed.sep l, e.tagKey.sep l, e.wordKey.sep l,
     e.tagCoins.sep l, e.wordCoins.sep l⟩
  exact sep.full r (Nat.le_refl _) (x := x) (y := y)
    (History.sample_length (a.kv l) r (independentRun (a.sp l) (a.kv l)) q (C l) hx)
    (History.sample_length (a.kv l) r (independentRun (a.sp l) (a.kv l)) q' (C l) hy) same

include I in
/-- One-hot disclosure uses one bit per block per slot. -/
theorem width (r : Role) (C : Coalition M) :
    Polynomial (disclosureWidth (setting M r C)) :=
  polynomial_le (I.slots.mul (I.poly 2)) (fun l => Nat.mul_le_mul_left _ (I.operations l).dimN)

/-- Privacy for a given role and coalition, for every faithful public
    serialization in this layout. -/
theorem private_view (hard : Hardness I) (range : Birthday M) (r : Role) (C : Coalition M)
    (out : a.Format r C) :
    Private (c := setting M r C) (leakBits (setting M r C)) out.law := by
  have pins (l : Nat) := disclosure_pins (wireLayout M l) (M l).n (M l).m
    (fun p => (BitLayout.disclosure_bits (M l).n (M l).m p).mp)
  have dt := hard.dpfT.dpf I.tagKey.compiles
  have dw := hard.dpfW.dpf I.wordKey.compiles
  have db := hard.prfDb.prf I.db.compiles
  have stash := hard.prfStash.prf I.stash.compiles
  have pad := hard.prfPad.prf I.pad.compiles
  cases r with
  | data side =>
    have h := data_server_private M side C _ I.v I.poly I.catalogue a.sp a.kv a.data a.labels
      a.genT a.genW I.slots ((hard.dataPRG side).prg I.dataStream.compiles) dt dw db stash pad range
    exact private_of_typed out I.dataCoins (I.width _ C) pins
      (independent_private M (.data side) C a.sp a.kv a.independent _ h)
  | dealer =>
    have h := shuffler_private M C _ I.v I.poly I.catalogue a.sp a.kv a.dealer a.labels
      a.genT a.genW I.slots (hard.dealerPRG.prg I.dealerStream.compiles) dt dw db stash pad range
    exact private_of_typed out I.dealerCoins (I.width _ C) pins
      (independent_private M .dealer C a.sp a.kv a.independent _ h)

/-- A single negligible upper bound for any error anywhere in the
    reconstructed vector. No union bound over possible histories. -/
theorem correct (hard : Hardness I) (range : Birthday M) :
    NegligibleRate (fun l => independentBad (a.sp l) (a.kv l)) :=
  independent_collisions_negligible M a.sp a.kv a.independent
    (collisions_negligible M _ I.v I.poly (fun l => (I.catalogue l).gates)
      a.sp a.kv a.data a.labels (hard.prfDb.prf I.db.compiles)
      (hard.prfStash.prf I.stash.compiles) (hard.prfPad.prf I.pad.compiles) range)

end Implementation

/-- **The block-store theorem.** The probability of any incorrect output
    in the whole interval is negligible. Each joint view has a faithful
    polynomial-width encoding. For every such format a single polynomial-size
    NAND simulator gets only the disclosed indices and fresh fair bits,
    before the history and randomized observer are chosen. -/
theorem block_store_security (I : Implementation a) (hard : Hardness I) (range : Birthday M) :
    (∀ q : ∀ l, Trace (M l).n (M l).m,
      NegligibleRate fun l => independentError (a.sp l) (a.kv l) (q l)) ∧
    (∀ r C, Nonempty (a.Format r C) ∧
      ∀ out : a.Format r C, Private (c := setting M r C) (leakBits (setting M r C)) out.law) :=
  ⟨independent_correct M a.sp a.kv (I.correct hard range),
    fun r C => ⟨I.has_format r C, I.private_view hard range r C⟩⟩

end Shark.Protocol
