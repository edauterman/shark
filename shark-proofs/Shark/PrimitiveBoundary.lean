import Shark.Channels

/-! Primitive-call boundary for one Appendix B epoch. The local core and its
    client overlap are retained by the observer. Real kernels describe the wire
    distribution conditional on the functional call inputs and outputs already
    sampled by the core. This factorization requires a shared-output Gold with
    the prescribed fresh output split. It is an instantiation obligation. -/
namespace Shark.PrimitiveBoundary

open Channels AppendixB
open StashDPF (Scheme Tag Word)
open PrimitiveCalls (Law)

inductive Site (m : Nat)
  | gold (which : GoldCall m)
  | packet (slot : Fin m) (which : Packet)

def setupSites (i : Fin m) : Site m := .gold (.pad i)
def getSites (i : Fin m) : List (Site m) :=
  [.packet i (.query .first), .packet i (.query .second), .gold (.stash i), .gold (.db i),
   .packet i (.reply .first), .packet i (.reply .second)]

def schedule (m : Nat) : List (Site m) :=
  (List.finRange m).map setupSites ++ (List.finRange m).flatMap getSites

/-- The complete value supplied to a real Gold wire kernel. A query argument
    uses the core's index-share representation. Arithmetic conversion into the
    concrete Gold domain, including its wires, belongs to the instantiation. -/
structure GoldFrame (m k p : Nat) where
  keys : Tag p × Tag p
  inputs : LocalArgument m k × LocalArgument m k
  outputs : Tag p × Tag p

/-- Uniformly sampling the first coordinate before running the wire kernel
    specifies the externally randomized shared output of one functional call. -/
def freshFrame (keys : Tag p × Tag p) (inputs : LocalArgument m k × LocalArgument m k)
    (value first : Tag p) : GoldFrame m k p := ⟨keys, inputs, first, value - first⟩

theorem freshFrame_reconstructs (keys : Tag p × Tag p)
    (inputs : LocalArgument m k × LocalArgument m k) (value first : Tag p) :
    let f := freshFrame keys inputs value first
    f.outputs.1 + f.outputs.2 = value := by
  dsimp [freshFrame]
  grind only

def goldDisclosure (r : ShareRole) (f : GoldFrame m k p) : GoldPort m k p :=
  match r with
  | .shuffler => .dealer
  | .first => .data f.keys.1 f.inputs.1 f.outputs.1
  | .second => .data f.keys.2 f.inputs.2 f.outputs.2

/-- Private data for the real primitive challenger, including the actual
    delivered plaintext even when the observer is external to its endpoints. -/
structure Frames (m k p w : Nat) where
  gold : GoldCall m → GoldFrame m k p
  plaintext : Fin m → Packet → Plain k w

structure Ports (m k p w : Nat) (H : Type) where
  gold : GoldCall m → GoldPort m k p
  packet : Fin m → Packet → H × Option (Plain k w)

def dataPorts (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w))
    (headers : Fin m → Packet → H) (v : DataEpochView T W n m k G) : Ports m k p w H where
  gold
    | .db i => .data v.2.1.localKeys.1 (.query (v.2.2 i).query) (v.2.2 i).dbTag
    | .stash i => .data v.2.1.localKeys.2.1 (.query (v.2.2 i).query) (v.2.2 i).stashTag
    | .pad i => .data v.2.1.localKeys.2.2 (.publicSlot i) (v.2.1.stashDummy i)
  packet i msg := (headers i msg, packetPort (v.2.2 i).output.2 msg)

def clientPlain (c : ShareClientView k w) : Packet → Plain k w
  | .query .first => .query c.queryFirst
  | .query .second => .query c.querySecond
  | .reply .first => .reply c.replyFirst
  | .reply .second => .reply c.replySecond

def dealerPorts (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w))
    (headers : Fin m → Packet → H) (v : DealerEpochView T W n m k G D) : Ports m k p w H where
  gold _ := .dealer
  packet i msg := (headers i msg, (v.2 i).2.2.2.client.map (fun c => clientPlain c msg))

/-- Any exposed remote values must agree with the same raw core trace. -/
structure Consistent (r : ShareRole) (f : Frames m k p w) (v : Ports m k p w H) : Prop where
  gold : ∀ j, v.gold j = goldDisclosure r (f.gold j)
  packet : ∀ i j a, (v.packet i j).2 = some a → f.plaintext i j = a

/-- Wires are tagged with their public invocation positions. -/
inductive Wire (m : Nat) (GW TW : Type)
  | gold (which : GoldCall m) (wire : GW)
  | packet (slot : Fin m) (which : Packet) (wire : TW)

abbrev History (m : Nat) (GW TW : Type) := List (Wire m GW TW)

/-- A kernel may condition on the earlier visible transcript (newest first).
    Real, private auxiliary data can also be fixed in the kernel's closure. -/
structure Real (m k p w : Nat) (H GW TW : Type) where
  gold : GoldCall m → GoldFrame m k p → History m GW TW → Law GW
  /-- The real observer's projection can include endpoint coins or state
      exactly when a corrupted endpoint sees this packet's plaintext. -/
  packet : Fin m → Packet → H → Plain k w → Bool → History m GW TW → Law TW

/-- A simulator sees only public event identity, local ports, earlier visible
    wires and its own coins. Private simulation state can be encoded by fixing
    a shared independent seed in this record and averaging over it externally. -/
structure Simulator (m k p w : Nat) (H GW TW Coin : Type) where
  coins : Law Coin
  gold : GoldCall m → GoldPort m k p → History m GW TW → Coin → GW
  packet : Fin m → Packet → H → Option (Plain k w) → History m GW TW → Coin → TW

def realStep (R : Real m k p w H GW TW) (f : Frames m k p w) (v : Ports m k p w H)
    (hist : History m GW TW) : Site m → Law (Wire m GW TW)
  | .gold j => (R.gold j (f.gold j) hist).map (.gold j)
  | .packet i j => (R.packet i j (v.packet i j).1 (f.plaintext i j) (v.packet i j).2.isSome hist).map (.packet i j)

def simStep (S : Simulator m k p w H GW TW Coin) (v : Ports m k p w H)
    (hist : History m GW TW) : Site m → Coin → Wire m GW TW
  | .gold j, u => .gold j (S.gold j (v.gold j) hist u)
  | .packet i j, u => .packet i j (S.packet i j (v.packet i j).1 (v.packet i j).2 hist u)

def run (K : History m GW TW → Site m → Law (Wire m GW TW))
    (test : History m GW TW → Rat) : List (Site m) → History m GW TW → Rat
  | [], hist => test hist.reverse
  | j :: rest, hist => (K hist j).mean fun a => run K test rest (a :: hist)

def realRun (R : Real m k p w H GW TW) (f : Frames m k p w) (v : Ports m k p w H)
    (test : History m GW TW → Rat) := run (realStep R f v) test (schedule m) []

def idealRun (S : Simulator m k p w H GW TW Coin) (v : Ports m k p w H)
    (test : History m GW TW → Rat) :=
  run (fun h j => S.coins.map (simStep S v h j)) test (schedule m) []

/-- Exact one-primitive challenge tests are used below; the entire retained
    core is available to the final test through its closure. -/
def LocalBounds (R : Real m k p w H GW TW) (S : Simulator m k p w H GW TW Coin)
    (f : Frames m k p w) (v : Ports m k p w H) (test : History m GW TW → Rat)
    (eg ec : Rat) : List (Site m) → History m GW TW → Prop
  | [], _ => True
  | j :: rest, hist =>
    let K := fun h s => S.coins.map (simStep S v h s)
    let check := fun a => run K test rest (a :: hist)
    ((realStep R f v hist j).mean check - (K hist j).mean check).abs ≤
      (match j with | .gold _ => eg | .packet .. => ec) ∧
    ∀ a, LocalBounds R S f v test eg ec rest (a :: hist)

private def cost (eg ec : Rat) : Site m → Rat
  | .gold _ => eg
  | .packet .. => ec

private theorem triangle (a b c : Rat) : (a-c).abs ≤ (a-b).abs + (b-c).abs := by
  unfold Rat.abs
  split <;> split <;> split <;> grind only

private theorem steps_bound (R : Real m k p w H GW TW) (S : Simulator m k p w H GW TW Coin)
    (f : Frames m k p w) (v : Ports m k p w H) (test : History m GW TW → Rat)
    (eg ec : Rat) (sites : List (Site m)) (hist : History m GW TW)
    (localB : LocalBounds R S f v test eg ec sites hist) :
    let K := fun h j => S.coins.map (simStep S v h j)
    (run (realStep R f v) test sites hist - run K test sites hist).abs ≤
      (sites.map (cost eg ec)).sum := by
  dsimp only
  induction sites generalizing hist with
  | nil => simp only [run, Rat.sub_self, Rat.abs_zero, List.map_nil, List.sum_nil]; exact Rat.le_refl
  | cons j rest ih =>
    let K := fun h s => S.coins.map (simStep S v h s)
    let a := fun x => run (realStep R f v) test rest (x :: hist)
    let b := fun x => run K test rest (x :: hist)
    let A := realStep R f v hist j
    let B := K hist j
    have htail : (A.mean a - A.mean b).abs ≤ (rest.map (cost eg ec)).sum :=
      Law.mean_bound A a b _ (fun x => ih (x :: hist) (localB.2 x))
    have hhead : (A.mean b - B.mean b).abs ≤ cost eg ec j := localB.1
    have ht := triangle (A.mean a) (A.mean b) (B.mean b)
    simp only [List.map_cons, List.sum_cons]
    rw [Rat.add_comm (cost eg ec j)]
    exact Rat.le_trans ht (Rat.le_trans (Rat.add_le_add_right.mpr htail) (Rat.add_le_add_left.mpr hhead))

private theorem schedule_cost (m : Nat) (eg ec : Rat) :
    ((schedule m).map (cost eg ec)).sum = (3 * (m : Rat))*eg + (4 * (m : Rat))*ec := by
  have setup (xs : List (Fin m)) :
      ((xs.map setupSites).map (cost eg ec)).sum = (xs.length : Rat)*eg := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Rat.natCast_add, ih]
      simp only [setupSites, cost]
      grind only
  have gets (xs : List (Fin m)) :
      ((xs.flatMap getSites).map (cost eg ec)).sum = (xs.length : Rat)*(2*eg+4*ec) := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.length_cons,
        Rat.natCast_add, ih, getSites, List.map_cons, List.sum_cons, List.map_nil,
        List.sum_nil, cost]
      grind only
  rw [schedule, List.map_append, List.sum_append, setup, gets, List.length_finRange]
  grind only

/-- Exactly three Gold invocations and four channel packets per slot, with
    the pad invocations batched at setup. The error bounds are per invocation. -/
theorem epoch_bound (R : Real m k p w H GW TW) (S : Simulator m k p w H GW TW Coin)
    (f : Frames m k p w) (v : Ports m k p w H) (test : History m GW TW → Rat)
    (eg ec : Rat) (h : LocalBounds R S f v test eg ec (schedule m) []) :
    (realRun R f v test - idealRun S v test).abs ≤ (3*(m : Rat))*eg + (4*(m : Rat))*ec := by
  rw [← schedule_cost]
  exact steps_bound R S f v test eg ec _ _ h

theorem mean_map (g : Law A) (f : A → B) (test : B → Rat) :
    (g.map f).mean test = g.mean (fun x => test (f x)) := by
  simp only [Law.mean, Law.map, List.map_map, List.length_map, Function.comp_def]

private theorem sum_div (xs : List A) (f : A → Rat) (d : Rat) :
    (xs.map fun x => f x / d).sum = (xs.map f).sum / d := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, Rat.div_def, Rat.zero_mul]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    simp only [Rat.div_def, Rat.add_mul]

theorem mean_pair (a : Law A) (b : Law B) (f : A × B → Rat) :
    (a.pair b).mean f = a.mean (fun x => b.mean (fun y => f (x,y))) := by
  have sums (xs : List A) :
      ((xs.flatMap fun x => b.samples.map (x,·)).map f).sum =
        (xs.map fun x => (b.samples.map (fun y => f (x,y))).sum).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, ih,
        List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
  simp only [Law.mean, Law.pair, sums, List.length_flatMap, List.length_map, List.map_const',
    List.sum_replicate_nat, Rat.natCast_mul, sum_div]
  simp only [Rat.div_def, Rat.inv_mul_rev, Rat.mul_assoc]

def tapeLaw (coins : Law C) : Nat → Law (List C)
  | 0 => ⟨[[]], by simp⟩
  | d+1 => (coins.pair (tapeLaw coins d)).map (fun pair => pair.1 :: pair.2)

def decodeSites (S : Simulator m k p w H GW TW Coin) (v : Ports m k p w H) :
    List (Site m) → History m GW TW → List Coin → History m GW TW
  | j :: rest, h, c :: cs => decodeSites S v rest ((simStep S v h j c) :: h) cs
  | _, h, _ => h.reverse

/-- A single deterministic decoder for each fixed tape, jointly producing all
    channel and Gold wires. The same callback retains the entire core view. -/
def decode (S : Simulator m k p w H GW TW Coin) (v : Ports m k p w H) :=
  decodeSites S v (schedule m) []

private theorem decode_eq (S : Simulator m k p w H GW TW Coin) (v : Ports m k p w H)
    (test : History m GW TW → Rat) (xs : List (Site m)) (h : History m GW TW) :
    run (fun h j => S.coins.map (simStep S v h j)) test xs h =
      (tapeLaw S.coins xs.length).mean (fun cs => test (decodeSites S v xs h cs)) := by
  induction xs generalizing h with
  | nil =>
    have hh (cs : List Coin) : decodeSites S v [] h cs = h.reverse := rfl
    simp only [run, hh, Law.mean_const]
  | cons j tail ih =>
    simp only [run, List.length_cons, tapeLaw, mean_map, mean_pair, decodeSites]
    exact congrArg (Law.mean S.coins) (funext fun c => ih _)

theorem idealRun_decode (S : Simulator m k p w H GW TW Coin) (v : Ports m k p w H)
    (test : History m GW TW → Rat) :
    idealRun S v test = (tapeLaw S.coins (schedule m).length).mean
      (fun cs => test (decode S v cs)) := decode_eq S v test _ _

/-- The two contracts talk about a *single primitive wire value*. Test classes
    may restrict attention to the concrete efficient callbacks of a reduction.
    A valid-frame predicate can impose Gold's algebra and encoding obligations. -/
structure Contracts (r : ShareRole) (R : Real m k p w H GW TW)
    (S : Simulator m k p w H GW TW Coin) (valid : GoldCall m → GoldFrame m k p → Prop)
    (goldTests : (GW → Rat) → Prop) (channelTests : (TW → Rat) → Prop)
    (eg ec : Rat) : Prop where
  gold : ∀ j frame h test, valid j frame → goldTests test →
    ((R.gold j frame h).mean test - S.coins.mean
      (fun c => test (S.gold j (goldDisclosure r frame) h c))).abs ≤ eg
  packet : ∀ i j hdr msg (atEndpoint : Bool) h test, channelTests test →
    ((R.packet i j hdr msg atEndpoint h).mean test - S.coins.mean (fun c =>
      test (S.packet i j hdr (if atEndpoint then some msg else none) h c))).abs ≤ ec

/-- An admissible test gets only the challenged wire. Its closure runs the
    ideal suffix and the joint observer, retaining prior wires and core state. -/
def Admissible (S : Simulator m k p w H GW TW Coin) (v : Ports m k p w H)
    (test : History m GW TW → Rat) (goldTests : (GW → Rat) → Prop)
    (channelTests : (TW → Rat) → Prop) : List (Site m) → History m GW TW → Prop
  | [], _ => True
  | site :: rest, h =>
    let check := fun a => run (fun h j => S.coins.map (simStep S v h j)) test rest (a :: h)
    (match site with
      | .gold j => goldTests (fun a => check (.gold j a))
      | .packet i j => channelTests (fun a => check (.packet i j a))) ∧
      ∀ a, Admissible S v test goldTests channelTests rest (a :: h)

theorem contracts_local (r : ShareRole) (R : Real m k p w H GW TW)
    (S : Simulator m k p w H GW TW Coin) (f : Frames m k p w) (v : Ports m k p w H)
    (test : History m GW TW → Rat) (sites : List (Site m)) (h : History m GW TW)
    (consistent : Consistent r f v) (framesValid : ∀ j, valid j (f.gold j))
    (bounds : Contracts r R S valid goldTests channelTests eg ec)
    (allowed : Admissible S v test goldTests channelTests sites h) :
    LocalBounds R S f v test eg ec sites h := by
  induction sites generalizing h with
  | nil => trivial
  | cons s rest ih =>
    constructor
    · let check := fun a => run (fun h j => S.coins.map (simStep S v h j)) test rest (a :: h)
      cases s with
      | gold j =>
        have hh := bounds.gold j (f.gold j) h (fun x => check (.gold j x)) (framesValid j) allowed.1
        simpa only [realStep, mean_map, simStep, consistent.gold] using hh
      | packet i j =>
        let checkWire := fun a => check (.packet i j a)
        have hh := bounds.packet i j (v.packet i j).1 (f.plaintext i j)
          (v.packet i j).2.isSome h checkWire allowed.1
        have eq : (if (v.packet i j).2.isSome then some (f.plaintext i j) else none) =
            (v.packet i j).2 := by
          cases hport : (v.packet i j).2 with
          | none => rfl
          | some a => simp only [Option.isSome_some, ↓reduceIte, consistent.packet i j a hport]
        rw [eq] at hh
        simpa only [realStep, mean_map, simStep] using hh
    · exact fun a => ih _ (allowed.2 a)

variable {Stream : Type}

/-- A single challenge supplies a whole hidden stream. Its consumer constructs
    the entire core trace and its primitive frames with that same stream.
    The two incident seeds and independent epoch randomness can be retained
    as arbitrary fixed auxiliary context in the consumer and final test. -/
def streamContinuation (S : Simulator m k p w H GW TW Coin)
    (material : Stream → V) (ports : V → Ports m k p w H)
    (test : V → History m GW TW → Rat) (u : Stream) : Rat :=
  idealRun S (ports (material u)) (test (material u))

theorem stream_epoch_bound (seeds : NonemptyEnumeration Seed) (expand : Seed → Stream)
    (streams : NonemptyEnumeration Stream) (material : Stream → V)
    (frames : Stream → Frames m k p w) (ports : V → Ports m k p w H)
    (R : Real m k p w H GW TW) (S : Simulator m k p w H GW TW Coin)
    (test : V → History m GW TW → Rat) (eg ec : Rat)
    (h : ∀ u, LocalBounds R S (frames u) (ports (material u)) (test (material u))
      eg ec (schedule m) []) :
    let a := PrimitiveCalls.seededStream seeds expand
    let b := PrimitiveCalls.independentStream streams
    let challenge := streamContinuation S material ports test
    (a.mean (fun u => realRun R (frames u) (ports (material u)) (test (material u))) -
      b.mean challenge).abs ≤ (3*(m : Rat))*eg + (4*(m : Rat))*ec +
        (a.mean challenge - b.mean challenge).abs := by
  dsimp only
  let a := PrimitiveCalls.seededStream seeds expand
  let b := PrimitiveCalls.independentStream streams
  let challenge := streamContinuation S material ports test
  let raw := fun u => realRun R (frames u) (ports (material u)) (test (material u))
  have he : (a.mean raw - a.mean challenge).abs ≤ (3*(m : Rat))*eg+(4*(m : Rat))*ec :=
    Law.mean_bound a raw challenge _ fun u => epoch_bound R S _ _ _ eg ec (h u)
  exact Rat.le_trans (triangle (a.mean raw) (a.mean challenge) (b.mean challenge))
    (Rat.add_le_add_right.mpr he)

end Shark.PrimitiveBoundary
