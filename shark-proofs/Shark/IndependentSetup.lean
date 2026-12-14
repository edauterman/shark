import Shark.BlockStorePrivacy
import Shark.Correct

/-! The two data servers independently draw the four stash and padding
    key shares. The reduction in `Experiment` draws two keys and their
    first shares instead. A bijection of *entire setup tapes* connects
    these experiments while preserving all subsequent uses of the keys,
    the setup coins and the shares appearing in corrupt parties' views. -/
namespace Shark.Protocol
open StashDPF (Tag Word)
open SecurityTheorem (Role)
open PrimitiveCalls (Law)
open Channels (Known)

variable {M : Model}

/-- The two additional inverse laws needed for independent share generation.
    The shuffler deals the database key, so its representation need only
    satisfy the left inverse already required in `KeyValue`. -/
structure IndependentKeys (kv : KeyValue M) : Prop where
  stash : ∀ t, kv.stash (kv.stashKey t) = t
  pad : ∀ t, kv.pad (kv.padKey t) = t

/-- All coordinates of `Keys × Shares` other than the stash and padding
    keys and their first shares. The last three fields are *output* shares
    of the ideal PRF calls, sampled independently of every key. -/
structure OtherSetup (M : Model) where
  db : M.D
  layout : Layout M.n M.m
  dbKeyShare : Tag M.p
  blocks : Addr M.n M.m → Word M.w
  dbDummy : Fin M.m → Tag M.p
  padOut : Fin M.m → Tag M.p
  stashOut : Fin M.m → Tag M.p
  dbOut : Fin M.m → Tag M.p

def otherSetup (u : Keys M × Shares M) : OtherSetup M :=
  ⟨u.1.db, u.1.layout, u.2.key.1, u.2.blocks, u.2.dbDummy, u.2.pad, u.2.stash, u.2.db⟩

/-- Each server draws its own (stash, padding) pair. -/
abbrev SetupDraw (M : Model) :=
  OtherSetup M × (Tag M.p × Tag M.p) × (Tag M.p × Tag M.p)

/-- Reconstruct the ideal functionality's key inputs from the four local
    coins. Each key comes from the sum of its two independently drawn shares. -/
def decodeSetup (kv : KeyValue M) (u : SetupDraw M) : Keys M × Shares M :=
  let o := u.1
  let a := u.2.1
  let b := u.2.2
  (⟨o.db, kv.stashKey (a.1 + b.1), kv.padKey (a.2 + b.2), o.layout⟩,
   ⟨(o.dbKeyShare, a), o.blocks, o.dbDummy, o.padOut, o.stashOut, o.dbOut⟩)

private theorem sum_sub_share {p : Nat} (a b : Tag p) : (a + b) - a = b := by grind only

private theorem share_sum {p : Nat} (a b : Tag p) : a + (b - a) = b := by grind only

/-- Both data servers see exactly their actual local coins as the key
    shares used in every call, including on colliding keys. -/
theorem local_key_shares (kv : KeyValue M) (hk : IndependentKeys kv) (u : SetupDraw M)
    (rest : Rest M) :
    let k := (decodeSetup kv u).1
    let c := join (decodeSetup kv u).2 rest
    (dataSetup (kv.at k) .first k c).localKeys.2 = u.2.1 ∧
    (dataSetup (kv.at k) .second k c).localKeys.2 = u.2.2 := by
  simp only [decodeSetup, join, dataSetup, KeyValue.at, ArithmeticWire.own, share,
    hk.stash, hk.pad, sum_sub_share, and_self]

/-- Recover the two pairs of local coins from the reduction's setup tape. -/
def setupIso (kv : KeyValue M) (hk : IndependentKeys kv) :
    Iso (SetupDraw M) (Keys M × Shares M) where
  toFun := decodeSetup kv
  invFun u := (otherSetup u, u.2.key.2,
    (kv.stash u.1.stash - u.2.key.2.1, kv.pad u.1.pad - u.2.key.2.2))
  left_inv u := by
    simp only [otherSetup, decodeSetup, hk.stash, hk.pad, sum_sub_share]
  right_inv u := by
    simp only [otherSetup, decodeSetup, share_sum, kv.stash_key, kv.pad_key]

/-- Project a complete list and deduplicate it to enumerate the other
    coordinates uniformly. Its ordering has no effect on the joint law. -/
noncomputable def otherSetupEnum (sp : Sampling M) : NonemptyEnumeration (OtherSetup M) := by
  let e := Uniform.prod sp.keys sp.shares
  let z := e.tapes[0]'e.positive
  let cover : TapeCover (Keys M × Shares M) := ⟨e.tapes, e.complete⟩
  let all := cover.mapOnto otherSetup fun o =>
    ⟨(⟨o.db, z.1.stash, z.1.pad, o.layout⟩,
      ⟨(o.dbKeyShare, z.2.key.2), o.blocks, o.dbDummy, o.padOut, o.stashOut, o.dbOut⟩), rfl⟩
  exact all.enumeration (otherSetup z)

def tagEnum (p : Nat) : NonemptyEnumeration (Tag p) :=
  ⟨List.finRange _, List.nodup_finRange _, List.mem_finRange, by simp⟩

/-- Product of the other setup coins with four independent uniform
    ring elements, two from each server. -/
noncomputable def setupDraws (sp : Sampling M) : NonemptyEnumeration (SetupDraw M) :=
  let pair := Uniform.prod (tagEnum M.p) (tagEnum M.p)
  Uniform.prod (otherSetupEnum sp) (Uniform.prod pair pair)

theorem setup_mean (sp : Sampling M) (kv : KeyValue M) (hk : IndependentKeys kv)
    (F : Keys M × Shares M → Rat) :
    ((Law.uniform (setupDraws sp)).mean fun u => F (decodeSetup kv u)) =
      (Law.uniform sp.keys).mean fun k => (Law.uniform sp.shares).mean fun sh => F (k, sh) := by
  exact (Uniform.mean_iso (setupDraws sp) (Uniform.prod sp.keys sp.shares)
    (setupIso kv hk) F).trans (Uniform.mean_prod sp.keys sp.shares F)

/-- Enumerate the three independent seeds in a fixed edge order. -/
def seedDraws (sp : Sampling M) : NonemptyEnumeration (Seeds M) :=
  PackedSecurity.enumerate (Uniform.prod sp.seeds (Uniform.prod sp.seeds sp.seeds))
    ⟨fun u => ⟨u.1, u.2.1, u.2.2⟩, fun s => (s.dealerOne, s.oneTwo, s.twoDealer),
      fun _ => rfl, fun _ => rfl⟩

/-- Reordering the independent seeds into a server's two incident seeds
    and the remaining seed leaves their joint distribution unchanged. -/
private theorem seedDraws_mean (sp : Sampling M) (r : Role) (F : Seeds M → Rat) :
    (Law.uniform (seedDraws sp)).mean F =
      (Law.uniform sp.seeds).mean fun prev => (Law.uniform sp.seeds).mean fun next =>
        (Law.uniform sp.seeds).mean fun z => F (seedsOf r ⟨prev, next⟩ z) := by
  let e : Iso (M.Seed × M.Seed × M.Seed) (Seeds M) :=
    ⟨fun p => seedsOf r ⟨p.1, p.2.1⟩ p.2.2,
     fun s => ((incident r s).prev, (incident r s).next, match r with
       | .dealer => s.oneTwo | .data .first => s.twoDealer | .data .second => s.dealerOne),
     by intro p; cases r with | dealer => rfl | data side => cases side <;> rfl,
     by intro s; cases r with | dealer => rfl | data side => cases side <;> rfl⟩
  rw [← Uniform.mean_iso (Uniform.prod sp.seeds (Uniform.prod sp.seeds sp.seeds))
    (seedDraws sp) e F, Uniform.mean_prod]
  apply congrArg
  funext a
  exact Uniform.mean_prod sp.seeds sp.seeds (fun p => F (seedsOf r ⟨a, p.1⟩ p.2))

/-- One source of all randomness for the outputs and all role views. It
    samples the servers' four local key shares independently. The three
    pairwise seeds and remaining coins are independent of setup. -/
noncomputable def independentRun (sp : Sampling M) (kv : KeyValue M) :
    Law (Seeds M × Keys M × Coins M) :=
  ((Law.uniform (seedDraws sp)).pair
    ((Law.uniform (setupDraws sp)).pair (Law.uniform sp.rest))).map fun u =>
    let a := decodeSetup kv u.2.1
    (u.1, a.1, join a.2 u.2.2)

/-- The Appendix B experiment with independent local key shares. -/
noncomputable def independentActual (sp : Sampling M) (kv : KeyValue M) (r : Role)
    (q : Trace M.n M.m) (C : Fin M.m → Bool) : Law (Known M.Seed × Full M r) :=
  (independentRun sp kv).map fun u => view kv r u.2.1 u.1 u.2.2 q C

/-- Exact equality of the full view distributions for every test, with
    no assumptions on the test's cost or the absence of label collisions. -/
theorem independentActual_mean (sp : Sampling M) (kv : KeyValue M) (hk : IndependentKeys kv)
    (r : Role) (q : Trace M.n M.m) (C : Fin M.m → Bool)
    (f : Known M.Seed × Full M r → Rat) :
    (independentActual sp kv r q C).mean f = (actual sp kv r q C).mean f := by
  simp only [independentActual, independentRun, actual, PrimitiveBoundary.mean_map,
    PrimitiveBoundary.mean_pair]
  rw [seedDraws_mean sp r]
  apply congrArg
  funext prev
  apply congrArg
  funext next
  apply congrArg
  funext z
  exact setup_mean sp kv hk (fun a => (Law.uniform sp.rest).mean fun rest =>
    f (view kv r a.1 (seedsOf r ⟨prev, next⟩ z) (join a.2 rest) q C))

/-- Replace the analytic key sampler by independent local shares while
    keeping the same simulator and the same observer class. -/
theorem independent_private (models : Nat → Model) (r : Role)
    (C : ∀ l, Fin (models l).m → Bool)
    (sp : ∀ l, Sampling (models l)) (kv : ∀ l, KeyValue (models l))
    (hk : ∀ l, IndependentKeys (kv l))
    (P : PaperPrivacy.Programs (setting models r C)
      (fun l => Known (models l).Seed × Full (models l) r))
    (h : PaperPrivacy.Secure (setting models r C) P
      (fun l q => actual (sp l) (kv l) r q (C l))) :
    PaperPrivacy.Secure (setting models r C) P
      (fun l q => independentActual (sp l) (kv l) r q (C l)) := by
  obtain ⟨S, cost, secure⟩ := h
  refine ⟨S, cost, fun q D test => ?_⟩
  have means (l : Nat) := independentActual_mean (sp l) (kv l) (hk l) r (q l) (C l)
  simpa only [PaperPrivacy.acceptance, means] using secure q D test

open Circuits
open ConcreteSecurity (bit)

/-- Under the left inverse in KeyValue, exact equality of the two setup
    distributions is equivalent to having the right inverse as well.
    This concerns the joint law, even though one server sees only one share. -/
theorem independent_shares_iff {K : Type} {p : Nat} (keys : NonemptyEnumeration K)
    (ring : NonemptyEnumeration (Tag p)) (value : K → Tag p) (key : Tag p → K)
    (left : ∀ k, key (value k) = k) :
    (∀ F : Tag p × Tag p → Rat,
      ((Law.uniform keys).mean fun k => (Law.uniform ring).mean fun a => F (a, value k - a)) =
      (Law.uniform ring).mean fun a => (Law.uniform ring).mean fun b => F (a, b)) ↔
    ∀ t, value (key t) = t := by
  refine ⟨fun h t => ?_, fun right => independent_shares keys ring value key left right⟩
  let P : Tag p × Tag p → Bool := fun z => decide (value (key (z.1 + z.2)) ≠ z.1 + z.2)
  have always (k : K) (a : Tag p) : bit (P (a, value k - a)) = 0 := by
    have sum : a + (value k - a) = value k := by grind only
    simp [P, sum, left, bit]
  let e := Uniform.prod ring ring
  have zero : prob e P = 0 := by
    rw [← mean_bit, Uniform.mean_prod, ← h (fun z => bit (P z))]
    simp only [always, Law.mean_const]
  apply Classical.byContradiction
  intro neq
  have count : 0 < e.tapes.countP P :=
    List.countP_pos_iff.mpr ⟨(t, 0), e.complete _, by simpa [P] using neq⟩
  have pos : (0 : Rat) < (e.tapes.countP P : Rat) := Rat.natCast_pos.mpr count
  unfold prob at zero
  have eq := congrArg (fun x : Rat => x * (e.tapes.length : Rat)) zero
  rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr e.positive)), Rat.zero_mul] at eq
  exact Rat.ne_of_gt pos eq

/-! ### Correctness for the same setup experiment -/

open EpochBound (NegligibleRate)

/-- Either label table contains a collision. -/
def labelCollision (k : Keys M) : Bool :=
  BlockStore.dataBad M.db M.stash M.pad (dataKeyIso.toFun k)

/-- Probability of a collision when servers sample their own shares. -/
noncomputable def independentBad (sp : Sampling M) (kv : KeyValue M) : Rat :=
  TagSetup.badProbability (setupDraws sp) fun t => labelCollision (decodeSetup kv t).1

theorem independentBad_eq (sp : Sampling M) (kv : KeyValue M) (hk : IndependentKeys kv) :
    independentBad sp kv = TagSetup.badProbability sp.keys labelCollision := by
  have eq := setup_mean sp kv hk (fun t => bit (labelCollision t.1))
  simp only [Law.mean_const, mean_bit] at eq
  exact eq

/-- Apply this to `collisions_negligible` to transfer its negligible bound. -/
theorem independent_collisions_negligible (models : Nat → Model) (sp : ∀ l, Sampling (models l))
    (kv : ∀ l, KeyValue (models l)) (hk : ∀ l, IndependentKeys (kv l))
    (h : NegligibleRate (fun l => TagSetup.badProbability (sp l).keys labelCollision)) :
    NegligibleRate (fun l => independentBad (sp l) (kv l)) := by
  have eq l := independentBad_eq (sp l) (kv l) (hk l)
  simpa only [eq] using h

/-- All `m` reconstructed blocks, with the words in public packing order. -/
def intervalOutputs (k : Keys M) (s : Seeds M) (c : Coins M) (q : Trace M.n M.m)
    (i : Fin M.m) : Word (PackedFrames.packedWidth M.w M.d) :=
  PackedFrames.packWords (output k s c q (firstLane s c) i)
    (fun j => output k s c q (extraLane s c j) i)

def publicBlock (M : Model) (b : Fin M.n) : Word (PackedFrames.packedWidth M.w M.d) :=
  PackedFrames.packWords (M.store.database b) (fun j => M.words j b)

theorem intervalOutputs_correct (k : Keys M) (s : Seeds M) (c : Coins M) (q : Trace M.n M.m)
    (good : labelCollision k = false) (i : Fin M.m) :
    intervalOutputs k s c q i = publicBlock M (q i) := by
  have two := Bool.or_eq_false_iff.mp good
  have db : Function.Injective (M.db k.db) := TagSetup.injective_of_no_collision _ two.1
  have stash : Function.Injective (Tags.keyedTable M.stash M.pad (k.stash, k.pad)) :=
    TagSetup.injective_of_no_collision _ two.2
  simp only [intervalOutputs, output_correct k s c q db stash]
  rfl

/-- The failure event concerns the whole vector of returned blocks. -/
def outputFailure (M : Model) (q : Trace M.n M.m)
    (out : Fin M.m → Word (PackedFrames.packedWidth M.w M.d)) : Bool :=
  (List.finRange M.m).any fun i => out i != publicBlock M (q i)

noncomputable def independentError (sp : Sampling M) (kv : KeyValue M) (q : Trace M.n M.m) : Rat :=
  (independentRun sp kv).mean fun u =>
    bit (outputFailure M q (intervalOutputs u.2.1 u.1 u.2.2 q))

theorem independentError_bound (sp : Sampling M) (kv : KeyValue M) (q : Trace M.n M.m) :
    independentError sp kv q ≤ independentBad sp kv := by
  refine Rat.le_trans ((independentRun sp kv).mean_mono _
    (fun u => bit (labelCollision u.2.1)) ?_) ?_
  · intro u
    cases good : labelCollision u.2.1 with
    | true => exact (bit_unit _).2
    | false =>
      have correct := intervalOutputs_correct u.2.1 u.1 u.2.2 q good
      simp [outputFailure, correct, bit]
  · simp only [independentRun, PrimitiveBoundary.mean_map, PrimitiveBoundary.mean_pair,
      Law.mean_const, mean_bit]
    exact Rat.le_refl

/-- A single negligible collision bound suffices for the probability
    that *any* of the requests receives an incorrect packed block. -/
theorem independent_correct (models : Nat → Model) (sp : ∀ l, Sampling (models l))
    (kv : ∀ l, KeyValue (models l))
    (hbad : NegligibleRate (fun l => independentBad (sp l) (kv l)))
    (q : ∀ l, Trace (models l).n (models l).m) :
    NegligibleRate (fun l => independentError (sp l) (kv l) (q l)) := by
  refine EpochBound.negligible_transfer _ _ _ ?_ hbad negligible_zero
  intro l
  rw [Rat.add_zero]
  exact independentError_bound _ _ _

end Shark.Protocol
