import Shark.GoodRun
import Shark.ObserverCoverage

/-! The paper's hybrid model as an instantiation.

    Appendix A states security with the PRF evaluations done by an ideal
    functionality and with private channels between every pair of parties.
    In that model a corrupt party gets nothing from a PRF call beyond its own
    input and output shares, and nothing from a message it is not an endpoint
    of. Both are already in the modeled view, so the wires carry a constant.

    For this instantiation the two wire contracts hold with error zero
    against every test, so no restriction on the observer is needed. -/
namespace Shark.PrimitiveCalls.Law

/-- The law of a constant. -/
def point (a : A) : Law A := ⟨[a], Nat.zero_lt_one⟩

theorem mean_point (a : A) (f : A → Rat) : (point a).mean f = f a := by
  simp only [mean, point, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_cons, List.length_nil]
  grind only

end Shark.PrimitiveCalls.Law

namespace Shark.EndToEnd
open SecurityTheorem (Role)
open PrimitiveBoundary (Real Simulator Contracts Consistent History Site schedule run realRun
  idealRun realStep simStep tapeLaw)
open PrimitiveCalls (Law)
open ConcreteSecurity (bit)

variable (x : Parameters)

/-- Ideal PRF evaluation and private channels: every wire is a constant. -/
def idealReal (gw : x.GoldWire) (tw : x.PacketWire) : RealKernel x :=
  ⟨fun _ _ _ => Law.point gw, fun _ _ _ _ _ _ => Law.point tw⟩

def idealSim (gw : x.GoldWire) (tw : x.PacketWire) (c : x.Coin) : SimKernel x :=
  ⟨Law.point c, fun _ _ _ _ => gw, fun _ _ _ _ _ _ => tw⟩

/-- The wires of one epoch in that model. -/
def idealWires (gw : x.GoldWire) (tw : x.PacketWire) : Wire x :=
  (schedule x.m).map fun
    | .gold j => .gold j gw
    | .packet i j => .packet i j tw

private theorem zero_gap (a : Rat) : (a - a).abs ≤ 0 := by
  simp only [Rat.sub_self, Rat.abs_zero]; exact Rat.le_refl

theorem ideal_contracts (r : ShareRole) (gw : x.GoldWire) (tw : x.PacketWire) (c : x.Coin) :
    Contracts r (idealReal x gw tw) (idealSim x gw tw c) (fun _ _ => True) (fun _ => True)
      (fun _ => True) 0 0 := by
  constructor
  · intro j frame h test _ _
    simp only [idealReal, idealSim, Law.mean_point]
    exact zero_gap _
  · intro i j hdr msg atEndpoint h test _
    simp only [idealReal, idealSim, Law.mean_point]
    exact zero_gap _

private theorem run_point (K : History x.m x.GoldWire x.PacketWire → Site x.m →
      Law (PrimitiveBoundary.Wire x.m x.GoldWire x.PacketWire))
    (wire : Site x.m → PrimitiveBoundary.Wire x.m x.GoldWire x.PacketWire)
    (hK : ∀ h j, K h j = Law.point (wire j))
    (test : History x.m x.GoldWire x.PacketWire → Rat) (sites : List (Site x.m))
    (hist : History x.m x.GoldWire x.PacketWire) :
    run K test sites hist = test (hist.reverse ++ sites.map wire) := by
  induction sites generalizing hist with
  | nil => simp only [run, List.map_nil, List.append_nil]
  | cons j rest ih =>
    simp only [run, hK, Law.mean_point, ih, List.reverse_cons, List.map_cons, List.append_assoc,
      List.singleton_append]

/-- The real wires are that constant list. -/
theorem realRun_ideal (gw : x.GoldWire) (tw : x.PacketWire)
    (f : PrimitiveBoundary.Frames x.m x.k x.p (Width x))
    (v : PrimitiveBoundary.Ports x.m x.k x.p (Width x) x.Header) (test : Wire x → Rat) :
    realRun (idealReal x gw tw) f v test = test (idealWires x gw tw) := by
  have h := run_point x (realStep (idealReal x gw tw) f v)
    (fun | .gold j => .gold j gw | .packet i j => .packet i j tw)
    (fun h j => by cases j <;> rfl) test (schedule x.m) []
  simpa only [realRun, idealWires, List.reverse_nil, List.nil_append] using h

/-- So are the simulated wires. -/
theorem idealRun_ideal (gw : x.GoldWire) (tw : x.PacketWire) (c : x.Coin)
    (v : PrimitiveBoundary.Ports x.m x.k x.p (Width x) x.Header) (test : Wire x → Rat) :
    idealRun (idealSim x gw tw c) v test = test (idealWires x gw tw) := by
  have h := run_point x (fun h j => (idealSim x gw tw c).coins.map (simStep (idealSim x gw tw c) v h j))
    (fun | .gold j => .gold j gw | .packet i j => .packet i j tw)
    (fun h j => by cases j <;> rfl) test (schedule x.m) []
  simpa only [idealRun, idealWires, List.reverse_nil, List.nil_append] using h

/-- With constant wires the real game is a mean over the hidden seed, the
    tape and the keys of the test on the modeled run. -/
theorem realProbability_ideal {r : Role} (e : Instantiation x r) (t : Trial x r)
    (gw : x.GoldWire) (tw : x.PacketWire) (he : e.real = idealReal x gw tw) :
    realProbability x r e t =
      (Law.uniform e.hidden).mean fun z => (Law.uniform (realCoins x r t)).mean fun u =>
        (Law.uniform e.keys).mean fun k =>
          bit (t.test u.2 x.known (rawCore x r e t k ((opposite x r).put u.1 (expanded x r z)))
            (idealWires x gw tw)) := by
  simp only [realProbability, ConcreteSecurity.realGame, PrimitiveCalls.seededStream,
    PrimitiveBoundary.mean_map, ConcreteSecurity.expectation, he, realRun_ideal]

/-- With constant wires the ideal game is a mean over the simulator's tape
    and the uniform tables of the test on the simulator's core. -/
theorem idealProbability_ideal {r : Role} (e : Instantiation x r) (t : Trial x r)
    (gw : x.GoldWire) (tw : x.PacketWire) (c : x.Coin) (he : e.sim = idealSim x gw tw c) :
    idealProbability x r e t (simulate x r e.sim) =
      (Law.uniform t.coins).mean fun u => (Law.uniform e.random).mean fun key =>
        bit (t.test u.2 x.known (simCore x r (disclose t.corrupt t.query) key u.1)
          (idealWires x gw tw)) := by
  unfold idealProbability ConcreteSecurity.expectation
  apply congrArg
  funext u
  apply congrArg
  funext key
  have h := PrimitiveBoundary.idealRun_decode e.sim
    (ports x r (simCore x r (disclose t.corrupt t.query) key u.1))
    (fun hist => bit (t.test u.2 x.known (simCore x r (disclose t.corrupt t.query) key u.1) hist))
  rw [he, idealRun_ideal] at h
  rw [he]
  exact h.symm

/-- The sample spaces of one role's experiment. -/
structure Spaces (r : Role) where
  keys : NonemptyEnumeration (Key x r)
  random : NonemptyEnumeration (Table x r)
  collisionTables : NonemptyEnumeration (TagSetup.DataTape x.n x.m x.G)
  hidden : NonemptyEnumeration x.Seed
  streams : NonemptyEnumeration (StreamSpace x r)

/-- The hybrid model's instantiation. The key shares only label the ideal
    PRF calls' private frames, which no wire depends on. -/
def idealInst (r : Role) (sp : Spaces x r) (keyShares : Key x r → KeyShares x r)
    (splits : SplitInput x r) (gw : x.GoldWire) (tw : x.PacketWire) (c : x.Coin) :
    Instantiation x r where
  real := idealReal x gw tw
  sim := idealSim x gw tw c
  keys := sp.keys
  random := sp.random
  collisionTables := sp.collisionTables
  hidden := sp.hidden
  streams := sp.streams
  keyShares := keyShares
  splits := splits
  goldError := 0
  channelError := 0
  valid := fun _ _ => True
  goldTests := fun _ => True
  channelTests := fun _ => True
  contracts := ideal_contracts x (shareRole r) gw tw c

/-- An instantiation whose wire contracts hold against every test. -/
structure Unrestricted {r : Role} (e : Instantiation x r) : Prop where
  valid : ∀ j f, e.valid j f
  gold : ∀ f, e.goldTests f
  channel : ∀ f, e.channelTests f

theorem idealInst_unrestricted (r : Role) (sp : Spaces x r) (keyShares : Key x r → KeyShares x r)
    (splits : SplitInput x r) (gw : x.GoldWire) (tw : x.PacketWire) (c : x.Coin) :
    Unrestricted x (idealInst x r sp keyShares splits gw tw c) :=
  ⟨fun _ _ => trivial, fun _ => trivial, fun _ => trivial⟩

variable {x}

/-- In such an instantiation, a trial that keeps running the model on
    colliding keys is well formed, whatever its test. -/
theorem wellFormed_keepRunning {r : Role} {e : Instantiation x r} {t : Trial x r}
    (free : Unrestricted x e) (keep : KeepsRunning x r e t) : WellFormed x r e t :=
  wellFormed_of_total_tests x r e t free.gold free.channel (fun k a _ => keep.bad k a)
    (fun _ _ _ => free.valid _ _)

end Shark.EndToEnd
