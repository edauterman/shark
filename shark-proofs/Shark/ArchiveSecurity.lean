import Shark.EndToEnd
import Shark.PacedWire

namespace Shark.ArchiveSecurity
open PrimitiveCalls (Law)
open PrimitiveBoundary (mean_map mean_pair)

def point (b : B) : Law B := ⟨[b],Nat.zero_lt_one⟩

private def bank : (n : Nat) → (Fin n → Law B) → Law (Fin n → B)
  | 0, _ => point Fin.elim0
  | n+1, k => ((k 0).pair (bank n (fun i => k i.succ))).map (fun (b,tail) => Fin.cases b tail)

private theorem bank_marginal (n : Nat) (k : Fin n → Law B) (i : Fin n) (f : B → Rat) :
    (bank n k).mean (fun t => f (t i)) = (k i).mean f := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [bank,mean_map,mean_pair,Fin.cases_zero,Law.mean_const]
    · simp only [bank,mean_map,mean_pair,Fin.cases_succ,ih,Law.mean_const]

/-- Finite distribution of sampling x and then sampling k x. The bank
is a mathematical representation allowing arbitrary finite denominators;
the expectation equation permits sampling just the selected branch. -/
def bind (g : Law A) (k : A → Law B) : Law B :=
  ((Law.uniform (PacedWire.indices g)).pair (bank _ (fun i => k (g.samples.get i)))).map
    (fun (i,choices) => choices i)

theorem mean_bind (g : Law A) (k : A → Law B) (f : B → Rat) :
    (bind g k).mean f = g.mean (fun x => (k x).mean f) := by
  simp only [bind,mean_map,mean_pair,bank_marginal]
  conv => rhs; rw [← PacedWire.indexed_law g,mean_map]

open PrimitiveBoundary (History Site Wire)
def histories (step : History m GW TW → Site m → Law (Wire m GW TW)) :
    List (Site m) → History m GW TW → Law (History m GW TW)
  | [], h => point h.reverse
  | s :: ss, h => bind (step h s) fun a => histories step ss (a :: h)

theorem histories_mean (step : History m GW TW → Site m → Law (Wire m GW TW))
    (ss : List (Site m)) (h : History m GW TW) (f : History m GW TW → Rat) :
    (histories step ss h).mean f = PrimitiveBoundary.run step f ss h := by
  induction ss generalizing h with
  | nil =>
    exact (Law.mean_const (point h.reverse) (f h.reverse))
  | cons x xs ih => simp only [histories,mean_bind,ih,PrimitiveBoundary.run]

open EndToEnd (Parameters Instantiation Transcript Trial)
open SecurityTheorem (Role)

/-- Public parameters and sampling spaces for one store/epoch, fixed before
the secret page history and the observer. -/
structure Epoch (r : Role) where
  x : Parameters
  inst : Instantiation x r
  rawTapes : EndToEnd.SeparateRawCoins x r Unit
  tapes : NonemptyEnumeration (EndToEnd.Norm x r × Unit)

abbrev View {r : Role} (e : Epoch r) := Transcript e.x r

structure Exec {r : Role} (e : Epoch r) where
  trace : Trace e.x.n e.x.m
  corrupt : Fin e.x.m → Bool
  failure : EndToEnd.Key e.x r → EndToEnd.Raw e.x r →
    ConcreteSecurity.Failure e.x.m e.x.k e.x.p (EndToEnd.Width e.x) (EndToEnd.View e.x r)

variable (s : Role) (e : Epoch s)

def trial (h : Exec e) (o : View e → Bool) : Trial e.x s where
  query := h.trace
  corrupt := h.corrupt
  Aux := Unit
  rawCoins := e.rawTapes
  coins := e.tapes
  failure := h.failure
  test _ seeds v wire := o (seeds,v,wire)

def realEpoch (h : Exec e) : Law (View e) :=
  let x := e.x
  let it := e.inst
  let t := trial s e h (fun _ => false)
  bind (PrimitiveCalls.seededStream it.hidden (EndToEnd.expanded x s)) fun z =>
    bind (Law.uniform (EndToEnd.realCoins x s t)) fun c => bind (Law.uniform it.keys) fun k =>
      let u := (EndToEnd.opposite x s).put c.1 z
      let v := EndToEnd.rawCore x s it t k u
      let f := EndToEnd.frames x s it t k u
      (histories (PrimitiveBoundary.realStep it.real f (EndToEnd.ports x s v))
        (PrimitiveBoundary.schedule x.m) []).map (fun wires => (x.known,v,wires))

def simEpoch (leak : Leakage e.x.n e.x.m) : Law (View e) :=
  bind (Law.uniform e.tapes) fun t => bind (Law.uniform e.inst.random) fun k =>
    (PrimitiveBoundary.tapeLaw e.inst.sim.coins (PrimitiveBoundary.schedule e.x.m).length).map
      (EndToEnd.simulate e.x s e.inst.sim leak k t.1)

def Allowed (h : Exec e) (o : View e → Bool) :=
  EndToEnd.WellFormed e.x s e.inst (trial s e h o)

def risk (h : Exec e) (o : View e → Bool) :=
  let x := e.x
  let it := e.inst
  let t := trial s e h o
  3*(x.m : Rat)*it.goldError + 4*(x.m : Rat)*it.channelError + EndToEnd.streamAdvantage x s it t +
    (PrimitiveBoundary.tapeLaw it.sim.coins (PrimitiveBoundary.schedule x.m).length).mean
      (EndToEnd.coreRisk x s it t)

theorem epoch_bound (h : Exec e) (o : View e → Bool) (ok : Allowed s e h o) :
    ((realEpoch s e h).mean (fun v => ConcreteSecurity.bit (o v)) -
      (simEpoch s e (disclose h.corrupt h.trace)).mean (fun v => ConcreteSecurity.bit (o v))).abs ≤
      risk s e h o := by
  simp only [realEpoch,simEpoch,mean_bind,mean_map,histories_mean]
  have bound := EndToEnd.finite_bound e.x s e.inst (trial s e h o) ok
  cases s <;> exact bound

variable {Q R : Type} (config : Q → Epoch s) (h : (j : Q) → Exec (config j))
    (test : R → List (PacedWire.Packed fun j => View (config j)) → Bool)

def realCalls (j : Q) := realEpoch s (config j) (h j)
def simCalls (j : Q) := simEpoch s (config j) (disclose (h j).corrupt (h j).trace)

/-- Charge a concrete primitive bound at the challenged invocation, for
the actual distribution of the real prefix, simulated suffix and observer
coins. The final observer sees all of these transcripts together. -/
def costs : List Q → PacedWire.Prefix R (fun j => View (config j)) → Rat
  | [], _ => 0
  | j :: js, pre =>
    let c := pre.pair (PacedWire.transcripts (simCalls s config h) js)
    c.mean (fun x => risk s (config j) (h j) (PacedWire.localTest j test x)) +
      costs js (PacedWire.extend pre j (realCalls s config h j))

/-- Only single-call Gold/transport tests arising on samples in the
archive's hybrid are subject to the primitive test-class premise. -/
def admissible : List Q → PacedWire.Prefix R (fun j => View (config j)) → Prop
  | [], _ => True
  | j :: js, pre =>
    let c := pre.pair (PacedWire.transcripts (simCalls s config h) js)
    (∀ x ∈ c.samples, Allowed s (config j) (h j) (PacedWire.localTest j test x)) ∧
      admissible js (PacedWire.extend pre j (realCalls s config h j))

theorem losses_bounded (qs : List Q) (pre : PacedWire.Prefix R (fun j => View (config j)))
    (ok : admissible s config h test qs pre) :
    PacedWire.losses (realCalls s config h) (simCalls s config h) test qs pre ≤ costs s config h test qs pre := by
  induction qs generalizing pre with
  | nil => exact Rat.le_refl
  | cons j js ih =>
    apply Rat.le_trans (Rat.add_le_add_left.mpr (ih _ ok.2))
    apply Rat.add_le_add_right.mpr
    let c := pre.pair (PacedWire.transcripts (simCalls s config h) js)
    change ((c.mean _) - (c.mean _)).abs ≤ c.mean _
    rw [← PacedWire.indexed_law c]
    simp only [mean_map]
    apply ConcreteSecurity.mean_error
    intro i
    exact epoch_bound s (config j) (h j) (PacedWire.localTest j test (c.samples.get i))
      (ok.1 _ (List.get_mem ..))

/-- Paced packed archive for any fixed provider, with independent concrete epochs. The
simulator receives start/template and the background clients' disclosures.
No store privacy premise appears. The terms in `costs` are Gold, channel,
PRG, single-key DPF, PRF and collision terms. -/
theorem browse_security {cfg : Fin n → Archive.Store} {Page R : Type}
    (s : Role) (config : PacedWire.Invocation cfg → Epoch s)
    (runs : Page → (j : PacedWire.Invocation cfg) → Exec (config j))
    (leak : Page → Archive.PageLeak) (published : Archive.PageLeak → PacedWire.PublicSchedule cfg)
    (actual : Page → PacedWire.PublicSchedule cfg) (paced : ∀ p, actual p = published (leak p))
    (background : Archive.PageLeak → (j : PacedWire.Invocation cfg) → Leakage (config j).x.n (config j).x.m)
    (disclosed : ∀ p j, disclose ((runs p j).corrupt) ((runs p j).trace) = background (leak p) j)
    (p : Page)
    (coins : Law R) (observe : R → PacedWire.PublicSchedule cfg →
      List (PacedWire.Packed (fun j => View (config j))) → Bool)
    (allowed : admissible s config (runs p) (fun r => observe r (published (leak p)))
      (published (leak p)).order (PacedWire.start coins)) :
    (PacedWire.browse (actual p) (realCalls s config (runs p)) coins observe -
      PacedWire.browse (published (leak p)) (fun j => simEpoch s (config j) (background (leak p) j))
        coins observe).abs ≤
      costs s config (runs p) (fun r => observe r (published (leak p)))
        (published (leak p)).order (PacedWire.start coins) := by
  let sim := fun (_ : Archive.PageLeak) j l => simEpoch s (config j) l
  have bound := PacedWire.browse_bound leak published actual paced background
    (fun page => realCalls s config (runs page)) sim coins observe p
  apply Rat.le_trans bound
  have same : (fun j => sim (leak p) j (background (leak p) j)) = simCalls s config (runs p) := by
    funext j
    exact congrArg (simEpoch s (config j)) (disclosed p j).symm
  rw [same]
  exact losses_bounded s config (runs p) _ _ _ allowed

end Shark.ArchiveSecurity
