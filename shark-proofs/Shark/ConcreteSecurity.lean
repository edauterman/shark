import Shark.ChannelsRaw
import Shark.Frames

/-! Composing the opposite-edge PRG, ordered primitive wires and pinned
    raw Appendix B epoch. The two incident seeds remain visible constants. -/
namespace Shark.ConcreteSecurity
open Channels AppendixB
open StashDPF (Scheme Tag Word)
open PrimitiveCalls (Law)

private theorem sum_add (xs : List X) (f g : X → Rat) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp [Rat.zero_add]
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; grind only

private theorem sum_div (xs : List X) (f : X → Rat) (d : Rat) :
    (xs.map fun x => f x/d).sum = (xs.map f).sum/d := by
  induction xs with
  | nil => simp [Rat.div_def]
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; simp only [Rat.div_def,Rat.add_mul]

private theorem sum_swap (xs : List X) (ys : List Y) (f : X → Y → Rat) :
    (xs.map fun x => (ys.map (f x)).sum).sum = (ys.map fun y => (xs.map (f · y)).sum).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil,List.sum_nil]
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [List.map_cons,List.sum_cons,Rat.zero_add]; exact ih
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,sum_add]

theorem mean_swap (a : Law X) (b : Law Y) (f : X → Y → Rat) :
    a.mean (fun x => b.mean (f x)) = b.mean (fun y => a.mean (f · y)) := by
  simp only [Law.mean,sum_div,sum_swap a.samples b.samples f]
  simp only [Rat.div_def]
  grind only

private theorem mean_add (g : Law X) (f h : X → Rat) :
    g.mean (fun x => f x + h x) = g.mean f + g.mean h := by
  simp only [Law.mean,sum_add,Rat.div_def,Rat.add_mul]

theorem mean_error (g : Law X) (f h b : X → Rat) (bound : ∀ x, (f x-h x).abs ≤ b x) :
    (g.mean f - g.mean h).abs ≤ g.mean b := by
  have point x : f x ≤ h x + b x ∧ h x ≤ f x + b x := by
    have e := bound x
    unfold Rat.abs at e; split at e <;> grind only
  have pos := g.mean_mono _ _ (fun x => (point x).1)
  have neg := g.mean_mono _ _ (fun x => (point x).2)
  rw [mean_add] at pos neg
  unfold Rat.abs; split <;> grind only

def bit (b : Bool) : Rat := if b then 1 else 0

private theorem count_bit (xs : List X) (f : X → Bool) :
    (xs.map fun x => bit (f x)).sum = (xs.countP f : Rat) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.countP_cons,ih,Rat.natCast_add]
    cases hx : f x <;> simp [bit] <;> grind only

/-- Same probability as the event-count game, extended to randomized
    continuations. Keep observer coins with protocol coins as in EpochBound. -/
def expectation (keys : NonemptyEnumeration K) (coins : NonemptyEnumeration (T × A))
    (f : K → T → A → Rat) := (Law.uniform coins).mean fun u => (Law.uniform keys).mean fun k => f k u.1 u.2

private theorem sum_cast (xs : List X) (f : X → Nat) :
    (xs.map fun x => (f x : Rat)).sum = ((xs.map f).sum : Rat) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,Rat.natCast_add]

theorem expectation_bit (keys : NonemptyEnumeration K) (coins : NonemptyEnumeration (T × A))
    (core : K → T → V) (obs : A → V → Bool) :
    expectation keys coins (fun k t a => bit (obs a (core k t))) = EpochBound.probability keys coins core obs := by
  simp only [expectation, Law.mean, Law.uniform, count_bit, sum_div, sum_cast,
    EpochBound.probability, Tags.acceptProbability, id_eq,Rat.natCast_mul]
  simp only [Rat.div_def,Rat.inv_mul_rev]
  grind only

private theorem uniform_symmetry (en : NonemptyEnumeration X) (perm : Iso X X) (f : X → Rat) :
    (Law.uniform en).mean (f ∘ perm.toFun) = (Law.uniform en).mean f := by
  have e : (en.tapes.map perm.toFun).Perm en.tapes := by
    apply (List.perm_ext_iff_of_nodup (en.nodup.map _ fun _ _ h eq =>
      h (by simpa only [perm.left_inv] using congrArg perm.invFun eq)) en.nodup).mpr
    intro x
    exact ⟨fun _ => en.complete _,fun _ => List.mem_map.mpr ⟨perm.invFun x,en.complete _,perm.right_inv x⟩⟩
  have perm_sum {as bs : List Rat} (p : as.Perm bs) : as.sum = bs.sum := by
    induction p with
    | nil => rfl
    | cons _ _ ih => simp only [List.sum_cons,ih]
    | swap => simp only [List.sum_cons]; grind only
    | trans _ _ ih ij => exact ih.trans ij
  have eq := perm_sum (e.map f)
  simp only [Law.uniform,Law.mean,←List.map_map,eq] 

private def prodEnum (a : NonemptyEnumeration X) (b : NonemptyEnumeration Y) :
    NonemptyEnumeration (X × Y) where
  tapes := ((Law.uniform a).pair (Law.uniform b)).samples
  positive := ((Law.uniform a).pair (Law.uniform b)).positive
  complete p := List.mem_flatMap.mpr ⟨p.1,a.complete _,List.mem_map.mpr ⟨p.2,b.complete _,rfl⟩⟩
  nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun x _ => b.nodup.map _ (fun _ _ h e => h (congrArg Prod.snd e)), ?_⟩
    apply List.Pairwise.imp _ a.nodup
    intro x y h a ha b hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    exact fun e => h (congrArg Prod.fst e)

/-- Overwriting the hidden coordinates with an *independent uniform* stream
    preserves the joint law of all tape coordinates and auxiliary coins. -/
theorem uniform_replace (L : ChannelsRaw.Coordinates T F) (rc : NonemptyEnumeration (T × A))
    (streams : NonemptyEnumeration F) (f : T → A → Rat) :
    (Law.uniform rc).mean (fun u => (Law.uniform streams).mean fun z => f (L.put u.1 z) u.2) =
    (Law.uniform rc).mean (fun u => f u.1 u.2) := by
  let swap : Iso ((T × A) × F) ((T × A) × F) :=
    ⟨fun ((t,a),z) => ((L.put t z,a),L.get t),fun ((t,a),z) => ((L.put t z,a),L.get t),
     by rintro ⟨⟨t,a⟩,z⟩; simp only [L.overwrite,L.write_read,L.read_write],
     by rintro ⟨⟨t,a⟩,z⟩; simp only [L.overwrite,L.write_read,L.read_write]⟩
  have hs := uniform_symmetry (prodEnum rc streams) swap (fun u => f u.1.1 u.1.2)
  change ((Law.uniform rc).pair (Law.uniform streams)).mean _ =
    ((Law.uniform rc).pair (Law.uniform streams)).mean _ at hs
  simp only [PrimitiveBoundary.mean_pair,Function.comp_apply,swap,Law.mean_const] at hs
  exact hs

abbrev DataStream (m p w : Nat) := Fin m → Tag p × Word w
abbrev DealerStream (m p w : Nat) := Fin m → (Tag p × Word w) × Word w
variable (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w))

private def readHidden (s : Beaver.Side) (e : RSSWire.Edges R) :=
  match s with | .first => e.e20 | .second => e.e01

private def putHidden (s : Beaver.Side) (e : RSSWire.Edges R) (r : R) :=
  match s with | .first => {e with e20 := r} | .second => {e with e01 := r}

def oppositeData (s : Beaver.Side) : ChannelsRaw.Coordinates (RawEpoch.Tape T W n m k) (DataStream m p w) where
  get t i := (readHidden s (t.1.1.2 i).1,readHidden s (t.1.1.2 i).2)
  put t z := (((t.1.1.1,fun i => (putHidden s (t.1.1.2 i).1 (z i).1,
    putHidden s (t.1.1.2 i).2 (z i).2)),t.1.2),t.2)
  read_write := by cases s <;> intros <;> rfl
  write_read := by cases s <;> intros <;> rfl
  overwrite := by cases s <;> intros <;> rfl

def oppositeDealer : ChannelsRaw.Coordinates (DealerCoins T W m k) (DealerStream m p w) where
  get t i := (((t.slots i).tagRSS.incoming,(t.slots i).rowRSS.incoming),(t.slots i).maskedReply)
  put t z := {t with slots := fun i => let c := t.slots i
    {c with tagRSS := {c.tagRSS with incoming := (z i).1.1}, rowRSS := {c.rowRSS with incoming := (z i).1.2},
            maskedReply := (z i).2}}
  read_write := by intros; rfl
  write_read := by intros; rfl
  overwrite := by intros; rfl

def dataExpansion (s : Beaver.Side) (expand : Expand m p w S) (seed : S) : DataStream m p w :=
  fun i => let u := expand (match s with | .first => .twoDealer | .second => .dealerOne) seed i
           (u.rssTag,u.rssBlock)

def dealerExpansion (expand : Expand m p w S) (seed : S) : DealerStream m p w :=
  fun i => let u := expand .oneTwo seed i
           ((u.rssTag,u.rssBlock),u.reply)


open PrimitiveBoundary (Real Simulator Ports History realRun idealRun LocalBounds schedule decode tapeLaw)

private theorem expectation_mean (keys : NonemptyEnumeration K) (rc : NonemptyEnumeration (X × A))
    (c : Law B) (f : K → X → A → B → Rat) :
    expectation keys rc (fun k x a => c.mean (f k x a)) =
    c.mean (fun b => expectation keys rc (fun k x a => f k x a b)) := by
  unfold expectation
  simp only [mean_swap (Law.uniform keys) c,mean_swap (Law.uniform rc) c]

private theorem expectation_replaced (keys : NonemptyEnumeration K) (rc : NonemptyEnumeration (X × A))
    (L : ChannelsRaw.Coordinates X F) (streams : NonemptyEnumeration F) (f : K → X → A → Rat) :
    (Law.uniform streams).mean (fun z => expectation keys rc (fun k t a => f k (L.put t z) a)) =
    expectation keys rc f := by
  unfold expectation
  rw [mean_swap]
  exact uniform_replace L rc streams (fun t a => (Law.uniform keys).mean fun k => f k t a)

private theorem expectation_bound (keys : NonemptyEnumeration K) (rc : NonemptyEnumeration (X × A))
    (f g : K → X → A → Rat) (b : Rat) (h : ∀ k x a, (f k x a - g k x a).abs ≤ b) :
    (expectation keys rc f - expectation keys rc g).abs ≤ b := by
  apply Law.mean_bound
  intro u
  exact Law.mean_bound _ _ _ b (fun k => h k u.1 u.2)

/-- The simulator executes ideal Gold and channel kernels in their public
    order alongside the supplied simulator for the core. -/
def simulated (keys : NonemptyEnumeration K) (rc : NonemptyEnumeration (X × A))
    (core : K → X → V) (ports : V → Ports m k p w H) (S : Simulator m k p w H GW TW Coin)
    (test : A → V → History m GW TW → Bool) :=
  expectation keys rc fun key t a =>
    let v := core key t
    idealRun S (ports v) (fun hist => bit (test a v hist))

def observer (S : Simulator m k p w H GW TW Coin) (ports : V → Ports m k p w H)
    (test : A → V → History m GW TW → Bool) (cs : List Coin) (a : A) (v : V) :=
  test a v (decode S (ports v) cs)

theorem scheduled_endpoint (keys : NonemptyEnumeration K) (rc : NonemptyEnumeration (X × A))
    (core : K → X → V) (ports : V → Ports m k p w H) (S : Simulator m k p w H GW TW Coin)
    (test : A → V → History m GW TW → Bool) :
    simulated keys rc core ports S test =
      (tapeLaw S.coins (schedule m).length).mean fun cs =>
        EpochBound.probability keys rc core (observer S ports test cs) := by
  unfold simulated
  simp only [PrimitiveBoundary.idealRun_decode]
  rw [expectation_mean]
  apply congrArg _
  funext cs
  exact expectation_bit keys rc core (observer S ports test cs)

/-- Expanding the *one* opposite seed and placing its coordinates on the
    raw tape precedes all core arithmetic and all scheduled real-wire calls. -/
def realGame (keys : NonemptyEnumeration K) (rc : NonemptyEnumeration (X × A))
    (L : ChannelsRaw.Coordinates X F) (seeds : NonemptyEnumeration Seed) (exp : Seed → F)
    (core : K → X → V) (frames : K → X → PrimitiveBoundary.Frames m k p w)
    (ports : V → Ports m k p w H) (R : Real m k p w H GW TW)
    (test : A → V → History m GW TW → Bool) :=
  (PrimitiveCalls.seededStream seeds exp).mean fun z =>
    expectation keys rc fun key t a =>
      let u := L.put t z
      let v := core key u
      realRun R (frames key u) (ports v) (fun hist => bit (test a v hist))

/-- Exact advantage of a one-stream PRG challenge with fresh independent
    keys, protocol and adversary coins, and an idealized primitive continuation. -/
def prgLoss (keys : NonemptyEnumeration K) (rc : NonemptyEnumeration (X × A))
    (L : ChannelsRaw.Coordinates X F) (seeds : NonemptyEnumeration Seed) (exp : Seed → F)
    (streams : NonemptyEnumeration F) (core : K → X → V) (ports : V → Ports m k p w H)
    (S : Simulator m k p w H GW TW Coin) (test : A → V → History m GW TW → Bool) :=
  let challenge := fun z => simulated keys rc (fun key t => core key (L.put t z)) ports S test
  ((PrimitiveCalls.seededStream seeds exp).mean challenge - (Law.uniform streams).mean challenge).abs

/-- Combine the scheduled boundary, one full hidden stream, and an exact raw-core reduction. -/
theorem compose (keys : NonemptyEnumeration K) (rc : NonemptyEnumeration (X × A))
    (L : ChannelsRaw.Coordinates X F) (seeds : NonemptyEnumeration Seed) (exp : Seed → F)
    (streams : NonemptyEnumeration F) (core : K → X → V)
    (frames : K → X → PrimitiveBoundary.Frames m k p w) (ports : V → Ports m k p w H)
    (R : Real m k p w H GW TW) (S : Simulator m k p w H GW TW Coin)
    (test : A → V → History m GW TW → Bool)
    (rkeys : NonemptyEnumeration J) (nc : NonemptyEnumeration (Y × A)) (sim : J → Y → V)
    (eg ec : Rat) (base : List Coin → Rat)
    (localH : ∀ key t a, LocalBounds R S (frames key t) (ports (core key t))
      (fun hist => bit (test a (core key t) hist)) eg ec (schedule m) [])
    (baseH : ∀ cs, (EpochBound.probability keys rc core (observer S ports test cs) -
      EpochBound.probability rkeys nc sim (observer S ports test cs)).abs ≤ base cs) :
    (realGame keys rc L seeds exp core frames ports R test - simulated rkeys nc sim ports S test).abs ≤
      (3*(m : Rat))*eg + (4*(m : Rat))*ec + prgLoss keys rc L seeds exp streams core ports S test +
      (tapeLaw S.coins (schedule m).length).mean base := by
  let challenge := fun z => simulated keys rc (fun key t => core key (L.put t z)) ports S test
  let a := PrimitiveCalls.seededStream seeds exp
  let I := simulated keys rc core ports S test
  have first : (realGame keys rc L seeds exp core frames ports R test - a.mean challenge).abs ≤
      (3*(m : Rat))*eg + (4*(m : Rat))*ec := by
    apply Law.mean_bound
    intro z
    apply expectation_bound
    intros key t aux
    exact PrimitiveBoundary.epoch_bound R S _ _ _ eg ec (localH key (L.put t z) aux)
  have eq : (Law.uniform streams).mean challenge = I :=
    expectation_replaced keys rc L streams
      (fun key t aux => idealRun S (ports (core key t)) (fun hist => bit (test aux (core key t) hist)))
  have second : (a.mean challenge - I).abs = prgLoss keys rc L seeds exp streams core ports S test := by
    rw [← eq]; rfl
  have third : (I - simulated rkeys nc sim ports S test).abs ≤ (tapeLaw S.coins (schedule m).length).mean base := by
    dsimp only [I]
    rw [scheduled_endpoint,scheduled_endpoint]
    exact mean_error _ _ _ _ baseH
  unfold Rat.abs at first second third ⊢
  split at first <;> split at second <;> split at third <;> split <;> grind only


open PrimitiveBoundary (Contracts Admissible Consistent)

variable [DecidableEq G] (pub : Public n k w p G)
    (db : D → Tags.Table n m G) (stash : K → Fin n → G) (pad : P → Fin m → G)

private def unitDecoder : Decoder m k p w H Unit Unit := ⟨fun _ => (),fun _ => ()⟩

/-- All behavior on colliding keys can be selected by the instantiation;
    only agreement of the actually exposed primitive endpoints is used there. -/
structure Failure (m k p w : Nat) (V : Type) where
  view : V
  frames : PrimitiveBoundary.Frames m k p w

section Data
variable (s : Beaver.Side) (C : Fin m → Bool) (q : Trace n m)
    (expand : Expand m p w Seed) (known : Known Seed) (headers : Fin m → Packet → H)
    (keys : NonemptyEnumeration (DataKeyTape n m D K P))
    (random : NonemptyEnumeration (TagSetup.DataTape n m G)) (alphabet : NonemptyEnumeration G)
    (rc : NonemptyEnumeration (RawEpoch.Tape T W n m k × A))
    (nc : NonemptyEnumeration (DataCoins T W n m k × A))
    (keyValues : DataKeyTape n m D K P → Frames.KeyValues p)
    (fail : DataKeyTape n m D K P → RawEpoch.Tape T W n m k → Failure m k p w (DataEpochView T W n m k G))

def dataCore (kt : DataKeyTape n m D K P) (t : RawEpoch.Tape T W n m k) :=
  BlockStore.dataRun T W pub db stash pad s C q (fun key u => (fail key u).view) kt
    (ChannelsRaw.pinRawData T W s expand known t)

def dataFrames (kt : DataKeyTape n m D K P) (t : RawEpoch.Tape T W n m k) :=
  let u := ChannelsRaw.pinRawData T W s expand known t
  if BlockStore.dataBad db stash pad kt then (fail kt u).frames else
    Frames.data T W ⟨pub,TagSetup.dataKeys db stash pad kt,q,C⟩ s (keyValues kt) u

def dataRisk (obs : A → DataEpochView T W n m k G → Bool) :=
  let prepare := pinData (n := n) (k := k) T W s expand known
  let leak := disclose C q
  let P := fun cut => EpochBound.probability keys nc (fun kt t =>
    dataHybrid T W pub db stash pad s q leak cut kt (prepare t)) obs
  let finish := fun (u : DataCoins T W n m k × A) tags => obs u.2 (dataEpoch T W s pub leak
    tags (prepare u.1).setup (prepare u.1).slots (simulatedLookups T W (party s) (prepare u.1).dpf))
  losses P (4*m) + TagSetup.tableAdvantage keys random nc (TagSetup.dataKeys db stash pad)
    (fun u t => finish u (TagSetup.dataReal q t)) +
    TagSetup.tableAdvantage keys random KeyCollisions.unitCoins (TagSetup.dataKeys db stash pad)
    (fun _ => KeyCollisions.eitherTable) + 3 * TagSetup.birthdayRate (n+m) alphabet.tapes.length

/-- Joint numerical bound for either data server, its two actual incident
    seeds, and all colluding clients. Gold admissibility and correctness of
    the field encoding are required only on their individual call frames. -/
theorem data_security (hidden : NonemptyEnumeration Seed) (streams : NonemptyEnumeration (DataStream m p w))
    (R : Real m k p w H GW TW) (S : Simulator m k p w H GW TW Coin)
    (test : A → Known Seed → DataEpochView T W n m k G → History m GW TW → Bool)
    (eg ec : Rat) (valid : GoldCall m → PrimitiveBoundary.GoldFrame m k p → Prop)
    (gtests : (GW → Rat) → Prop) (ctests : (TW → Rat) → Prop)
    (bounds : Contracts (Frames.asRole s) R S valid gtests ctests eg ec)
    (badCons : ∀ kt t, BlockStore.dataBad db stash pad kt = true →
      Consistent (Frames.asRole s) (fail kt t).frames (PrimitiveBoundary.dataPorts T W headers (fail kt t).view)) :
    let core := dataCore T W pub db stash pad s C q expand known fail
    let frames := dataFrames T W pub db stash pad s C q expand known keyValues fail
    let ports := PrimitiveBoundary.dataPorts (n := n) (G := G) T W headers
    let obs := fun a => test a known
    let sim := fun kt t => dataSimulator T W pub s (disclose C q) kt (pinData T W s expand known t)
    let L := oppositeData (n := n) (k := k) T W s
    (∀ kt t j, valid j ((frames kt t).gold j)) →
    (∀ kt t a, Admissible S (ports (core kt t)) (fun h => bit (obs a (core kt t) h))
        gtests ctests (schedule m) []) →
    (realGame keys rc L hidden (dataExpansion s expand) core frames ports R obs -
      simulated random nc sim ports S obs).abs ≤
      (3*(m : Rat))*eg + (4*(m : Rat))*ec +
      prgLoss keys rc L hidden (dataExpansion s expand) streams core ports S obs +
      (tapeLaw S.coins (schedule m).length).mean fun cs =>
        dataRisk T W pub db stash pad s C q expand known keys random alphabet nc (observer S ports obs cs) := by
  dsimp only
  intro frameOK allowed
  apply compose
  · intro kt t a
    apply PrimitiveBoundary.contracts_local (Frames.asRole s) _ _ _ _ _ _ _ _ (frameOK kt t) bounds (allowed kt t a)
    simp only [dataCore,dataFrames,BlockStore.dataRun]
    split
    next h => exact badCons kt _ h
    next => exact Frames.data_consistent T W _ s _ _ headers
  · intro cs
    let obs := observer S (PrimitiveBoundary.dataPorts T W headers) (fun a => test a known) cs
    exact ChannelsRaw.data_raw_bound T W pub db stash pad s C q expand known headers
      (fun _ => unitDecoder) keys random alphabet rc nc (fun kt t => (fail kt t).view)
      (fun a v => obs a v.2.1)
end Data

section Dealer
variable (C : Fin m → Bool) (q : Trace n m)
    (expand : Expand m p w Seed) (known : Known Seed) (headers : Fin m → Packet → H)
    (keys : NonemptyEnumeration (DealerKeyTape n m D K P))
    (random : NonemptyEnumeration (TagSetup.DealerTape n m G D))
    (collisionTables : NonemptyEnumeration (TagSetup.DataTape n m G)) (alphabet : NonemptyEnumeration G)
    (coins : NonemptyEnumeration (DealerCoins T W m k × A))
    (splits : DealerKeyTape n m D K P → DealerEpoch.Splits n m p w)
    (shares : DealerKeyTape n m D K P → Frames.KeyValues p × Frames.KeyValues p)
    (fail : DealerKeyTape n m D K P → DealerCoins T W m k → Failure m k p w (DealerEpochView T W n m k G D))

def dealerCore (kt : DealerKeyTape n m D K P) (t : DealerCoins T W m k) :=
  BlockStore.dealerRun T W pub db stash pad C q splits (fun key u => (fail key u).view) kt
    (pinDealer T W expand known t)

def dealerFrames (kt : DealerKeyTape n m D K P) (t : DealerCoins T W m k) :=
  let u := pinDealer T W expand known t
  if BlockStore.dealerBad db stash pad kt then (fail kt u).frames else
    Frames.dealer T W pub (db kt.1.1) (Tags.keyedTable stash pad kt.2) kt.1.2 q (splits kt) (shares kt) u

def dealerRisk (obs : A → DealerEpochView T W n m k G D → Bool) :=
  let prepare := pinDealer (k := k) T W expand known
  let leak := disclose C q
  let P := fun cut => EpochBound.probability keys coins (fun kt t =>
    dealerHybrid T W pub db stash pad q leak cut kt (prepare t)) obs
  let finish := fun (u : DealerCoins T W m k × A) tags => obs u.2 (dealerEpoch T W pub leak
    tags (prepare u.1).slots (simulatedLookups T W .dealer (prepare u.1).dpf))
  losses P (4*m) + TagSetup.tableAdvantage keys random coins (TagSetup.dealerKeys stash pad)
    (fun u t => finish u (TagSetup.dealerReal db q t)) +
    TagSetup.tableAdvantage keys collisionTables KeyCollisions.unitCoins (BlockStore.dealerTables db stash pad)
    (fun _ => KeyCollisions.eitherTable) + 3 * TagSetup.birthdayRate (n+m) alphabet.tapes.length

/-- The dealer knows the database key and shuffle. The one opposite-edge
    PRG challenge comprises RSS masks and the response mask jointly. -/
theorem dealer_security (hidden : NonemptyEnumeration Seed) (streams : NonemptyEnumeration (DealerStream m p w))
    (R : Real m k p w H GW TW) (S : Simulator m k p w H GW TW Coin)
    (test : A → Known Seed → DealerEpochView T W n m k G D → History m GW TW → Bool)
    (eg ec : Rat) (valid : GoldCall m → PrimitiveBoundary.GoldFrame m k p → Prop)
    (gtests : (GW → Rat) → Prop) (ctests : (TW → Rat) → Prop)
    (bounds : Contracts .shuffler R S valid gtests ctests eg ec)
    (badCons : ∀ kt t, BlockStore.dealerBad db stash pad kt = true →
      Consistent .shuffler (fail kt t).frames (PrimitiveBoundary.dealerPorts T W headers (fail kt t).view)) :
    let core := dealerCore T W pub db stash pad C q expand known splits fail
    let frames := dealerFrames T W pub db stash pad q expand known splits shares fail
    let ports := PrimitiveBoundary.dealerPorts (n := n) (G := G) (D := D) T W headers
    let obs := fun a => test a known
    let sim := fun kt t => dealerSimulator T W pub db (disclose C q) kt (pinDealer T W expand known t)
    let L := oppositeDealer (k := k) T W
    (∀ kt t j, valid j ((frames kt t).gold j)) →
    (∀ kt t a, Admissible S (ports (core kt t)) (fun h => bit (obs a (core kt t) h))
        gtests ctests (schedule m) []) →
    (realGame keys coins L hidden (dealerExpansion expand) core frames ports R obs -
      simulated random coins sim ports S obs).abs ≤
      (3*(m : Rat))*eg + (4*(m : Rat))*ec +
      prgLoss keys coins L hidden (dealerExpansion expand) streams core ports S obs +
      (tapeLaw S.coins (schedule m).length).mean fun cs =>
        dealerRisk T W pub db stash pad C q expand known keys random collisionTables alphabet coins (observer S ports obs cs) := by
  dsimp only
  intro frameOK allowed
  apply compose
  · intro kt t a
    apply PrimitiveBoundary.contracts_local .shuffler _ _ _ _ _ _ _ _ (frameOK kt t) bounds (allowed kt t a)
    simp only [dealerCore,dealerFrames,BlockStore.dealerRun]
    split
    next h => exact badCons kt _ h
    next => exact Frames.dealer_consistent T W pub _ _ _ q (splits kt) _ C _ _ headers
  · intro cs
    let obs := observer S (PrimitiveBoundary.dealerPorts T W headers) (fun a => test a known) cs
    exact ChannelsRaw.dealer_raw_bound T W pub db stash pad C q expand known headers
      (fun _ => unitDecoder) keys random collisionTables alphabet coins splits (fun kt t => (fail kt t).view)
      (fun a v => obs a v.2.1)
end Dealer


open EpochBound (NegligibleRate)

theorem polynomial_product (m : Nat → Nat) (eps : Nat → Rat) (factor : Nat)
    (cap : ∃ a z : Nat, ∀ l, m l ≤ a * (l+1)^z)
    (nonneg : ∀ l, 0 ≤ eps l) (small : NegligibleRate eps) :
    NegligibleRate (fun l => (factor * (m l : Rat))*eps l) := by
  obtain ⟨b,z,hcap⟩ := cap
  -- The polynomial bound includes parameter zero. Only the tail is
  -- needed for negligibility, where l + 1 ≤ 2*l.
  let a := b * 2^z
  intro d c
  obtain ⟨N,hN⟩ := small (z+d) (factor*a*c)
  refine ⟨max N 1,fun l hl => ?_⟩
  have tail : m l ≤ a * l^z := by
    calc m l ≤ b * (l+1)^z := hcap l
      _ ≤ b * (2*l)^z := Nat.mul_le_mul_left b (Nat.pow_le_pow_left (by omega) z)
      _ = a * l^z := by rw [Nat.mul_pow, ← Nat.mul_assoc]
  have cap' : (m l : Rat) ≤ (a : Rat) * (l^z : Nat) := by exact_mod_cast tail
  have hp : (0 : Rat) ≤ (l^d : Nat) := by exact_mod_cast Nat.zero_le _
  have hc : (0 : Rat) ≤ c := by exact_mod_cast Nat.zero_le _
  have hf : (0 : Rat) ≤ factor := by exact_mod_cast Nat.zero_le _
  have one := Rat.mul_le_mul_of_nonneg_left cap' hf
  have bound := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right one (nonneg l)) hp) hc
  have limit := hN l (Nat.le_trans (Nat.le_max_left ..) hl)
  simp only [Nat.pow_add,Rat.natCast_mul] at limit
  grind only

/-- Asymptotic corollary of either real-kernel numerical theorem. The last
    term is its independent simulator-tape average of the named DPF, label
    and collision risks. A uniform negligible envelope for those primitive
    risks suffices even when the number of possible simulator tapes is large. -/
theorem negligible_lift (m : Nat → Nat) (B : Nat → Type) (coins : ∀ l, Law (B l))
    (risk : ∀ l, B l → Rat) (adv gold transport prg core : Nat → Rat)
    (numeric : ∀ l, adv l ≤ (3*(m l : Rat))*gold l + (4*(m l : Rat))*transport l +
      prg l + (coins l).mean (risk l))
    (slots : ∃ a z : Nat, ∀ l, m l ≤ a*(l+1)^z)
    (goldPos : ∀ l, 0 ≤ gold l) (goldSmall : NegligibleRate gold)
    (transPos : ∀ l, 0 ≤ transport l) (transSmall : NegligibleRate transport)
    (streamSmall : NegligibleRate prg)
    (coreBound : ∀ l t, risk l t ≤ core l) (coreSmall : NegligibleRate core) :
    NegligibleRate adv := by
  let g l := (3*(m l : Rat))*gold l
  let t l := (4*(m l : Rat))*transport l
  have hg : NegligibleRate g := polynomial_product m gold 3 slots goldPos goldSmall
  have ht : NegligibleRate t := polynomial_product m transport 4 slots transPos transSmall
  have mix l : (coins l).mean (risk l) ≤ core l := by
    simpa only [Law.mean_const] using (coins l).mean_mono _ (fun _ => core l) (coreBound l)
  have hnum l : adv l ≤ (g l + t l + prg l) + core l :=
    Rat.le_trans (numeric l) (Rat.add_le_add_left.mpr (mix l))
  exact EpochBound.negligible_transfer _ _ _ hnum
    (EpochBound.negligible_transfer _ _ _ (fun _ => Rat.le_refl)
      (EpochBound.negligible_transfer _ _ _ (fun _ => Rat.le_refl) hg ht) streamSmall) coreSmall

end Shark.ConcreteSecurity
