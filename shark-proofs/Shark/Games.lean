import Shark.EndToEnd

/-! Textbook games for the keyed primitives, stated against an arbitrary
    adversary, and the counting lemma that re-expresses one uniform experiment
    as another over a differently factored sample space. -/
namespace Shark.Games
open Tags (acceptProbability)
open PrimitiveCalls (Law)
open StashDPF (Scheme Tag Word Lane)
open ChannelsRaw (Coordinates)

/-- Independent uniform draws from two finite spaces. -/
def pairs (a : NonemptyEnumeration A) (b : NonemptyEnumeration B) : NonemptyEnumeration (A × B) where
  tapes := b.tapes.flatMap fun y => a.tapes.map fun x => (x, y)
  nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun y _ => a.nodup.map _ (fun _ _ h e => h (congrArg Prod.fst e)), ?_⟩
    apply List.Pairwise.imp _ b.nodup
    intro y z h u hu v hv
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
    exact fun e => h (congrArg Prod.snd e)
  complete p := List.mem_flatMap.mpr ⟨p.2, b.complete _, List.mem_map.mpr ⟨p.1, a.complete _, rfl⟩⟩
  positive := by
    simpa only [List.length_flatMap, List.length_map, List.map_const', List.sum_replicate_nat] using
      Nat.mul_pos b.positive a.positive

theorem accept_fraction (g : NonemptyEnumeration A) (c : NonemptyEnumeration R)
    (s : A → V) (t : R → V → Bool) :
    acceptProbability g c s t =
      (((pairs g c).tapes.countP fun x => t x.2 (s x.1) : Nat) : Rat) /
        (((pairs g c).tapes.length : Nat) : Rat) := by
  simp only [acceptProbability, pairs, List.countP_flatMap, List.countP_map, Function.comp_def,
    List.length_flatMap, List.length_map, List.map_const', List.sum_replicate_nat, Nat.mul_comm]

/-- Two uniform experiments agree when a bijection of their joint sample
    spaces carries one acceptance event to the other. -/
theorem accept_congr (g : NonemptyEnumeration A) (c : NonemptyEnumeration R)
    (g' : NonemptyEnumeration A') (c' : NonemptyEnumeration R')
    (s : A → V) (t : R → V → Bool) (s' : A' → V') (t' : R' → V' → Bool)
    (e : Iso (A × R) (A' × R'))
    (h : ∀ a r, t' (e.toFun (a,r)).2 (s' (e.toFun (a,r)).1) = t r (s a)) :
    acceptProbability g c s t = acceptProbability g' c' s' t' := by
  have joint : UniformEquivalent (fun x : A × R => t x.2 (s x.1))
      (fun y : A' × R' => t' y.2 (s' y.1)) := ⟨e, fun x => h x.1 x.2⟩
  have num := joint.eventCount_eq (pairs g c).tapes (pairs g' c').tapes (pairs g c).nodup
    (pairs g' c').nodup (pairs g c).complete (pairs g' c').complete id
  have den := joint.eventCount_eq (pairs g c).tapes (pairs g' c').tapes (pairs g c).nodup
    (pairs g' c').nodup (pairs g c).complete (pairs g' c').complete (fun _ => true)
  simp only [List.countP_true] at den
  simp only [id_eq] at num
  rw [accept_fraction, accept_fraction, num, den]

/-! ### The three games -/

/-- Pseudorandom generator. A randomized distinguisher is given by its
    acceptance probability on each candidate stream. -/
def prgAdvantage (seeds : NonemptyEnumeration S) (streams : NonemptyEnumeration Z)
    (G : S → Z) (D : Z → Rat) : Rat :=
  (((Law.uniform seeds).map G).mean D - (Law.uniform streams).mean D).abs

structure PRFAdversary (Tab : Type) where
  Coins : Type
  coins : NonemptyEnumeration Coins
  test : Coins → Tab → Bool

/-- Pseudorandom function family with a polynomial-size domain: the
    distinguisher reads the whole table of `F key`, or a uniform table. -/
def prfAdvantage (keys : NonemptyEnumeration Key) (tables : NonemptyEnumeration Tab)
    (F : Key → Tab) (A : PRFAdversary Tab) : Rat :=
  (acceptProbability keys A.coins F A.test - acceptProbability tables A.coins id A.test).abs

structure DPFAdversary (X Key : Type) where
  Coins : Type
  coins : NonemptyEnumeration Coins
  /-- Both challenge points are fixed by the adversary before it sees a key. -/
  points : Coins → X × X
  guess : Coins → Key → Bool

/-- Single-key privacy of a distributed point function. The adversary names
    two points and receives the `side` key of a pair generated for one of them.
    It never sees the generation coins or the other key. -/
def dpfAdvantage {X Y : Type} [DecidableEq X] [Add Y] [OfNat Y 0] [OfNat Y 1]
    (S : Scheme X Y) (side : StashDPF.Side) (gen : NonemptyEnumeration S.Coins)
    (A : DPFAdversary X S.Key) : Rat :=
  (acceptProbability gen A.coins id (fun r c =>
      A.guess r (StashDPF.selectKey side (S.gen (A.points r).1 c))) -
   acceptProbability gen A.coins id (fun r c =>
      A.guess r (StashDPF.selectKey side (S.gen (A.points r).2 c)))).abs

variable (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w))

/-- The same game for the key a corrupt evaluator receives on one lane. -/
def laneAdvantage (l : Lane) (gen : NonemptyEnumeration (l.Coin T W))
    (A : DPFAdversary (Tag p) (l.Key T W)) : Rat :=
  (acceptProbability gen A.coins id (fun r c =>
      A.guess r (StashDPF.receiveKey T W l (A.points r).1 c)) -
   acceptProbability gen A.coins id (fun r c =>
      A.guess r (StashDPF.receiveKey T W l (A.points r).2 c))).abs

theorem lane_leftTag (gen : NonemptyEnumeration T.Coins) (A : DPFAdversary (Tag p) T.Key) :
    laneAdvantage T W .leftTag gen A = dpfAdvantage T .left gen A := rfl
theorem lane_rightTag (gen : NonemptyEnumeration T.Coins) (A : DPFAdversary (Tag p) T.Key) :
    laneAdvantage T W .rightTag gen A = dpfAdvantage T .right gen A := rfl
theorem lane_leftWord (gen : NonemptyEnumeration W.Coins) (A : DPFAdversary (Tag p) W.Key) :
    laneAdvantage T W .leftWord gen A = dpfAdvantage W .left gen A := rfl
theorem lane_rightWord (gen : NonemptyEnumeration W.Coins) (A : DPFAdversary (Tag p) W.Key) :
    laneAdvantage T W .rightWord gen A = dpfAdvantage W .right gen A := rfl

/-! ### Security against a class of adversaries

    Lean functions carry no running time, so "efficient" cannot be defined
    inside the logic. Each assumption instead names the set of adversaries it
    is claimed for. A reduction is usable when it lands in that set. -/

structure PRGSecurity (seeds : NonemptyEnumeration S) (streams : NonemptyEnumeration Z) (G : S → Z) where
  admits : (Z → Rat) → Prop
  rate : Rat
  secure : ∀ D, admits D → prgAdvantage seeds streams G D ≤ rate

structure PRFSecurity (keys : NonemptyEnumeration Key) (tables : NonemptyEnumeration Tab)
    (F : Key → Tab) where
  admits : PRFAdversary Tab → Prop
  rate : Rat
  secure : ∀ A, admits A → prfAdvantage keys tables F A ≤ rate

/-- Single-key privacy of both point functions, for either evaluator key. -/
structure DPFSecurity (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w)) where
  tagCoins : NonemptyEnumeration T.Coins
  wordCoins : NonemptyEnumeration W.Coins
  tagAdmits : StashDPF.Side → DPFAdversary (Tag p) T.Key → Prop
  wordAdmits : StashDPF.Side → DPFAdversary (Tag p) W.Key → Prop
  rate : Rat
  tag : ∀ side A, tagAdmits side A → dpfAdvantage T side tagCoins A ≤ rate
  word : ∀ side A, wordAdmits side A → dpfAdvantage W side wordCoins A ≤ rate

namespace DPFSecurity
variable {T W} (a : DPFSecurity T W)

def gen : (l : Lane) → NonemptyEnumeration (l.Coin T W)
  | .leftTag => a.tagCoins | .leftWord => a.wordCoins
  | .rightTag => a.tagCoins | .rightWord => a.wordCoins

def admits : (l : Lane) → DPFAdversary (Tag p) (l.Key T W) → Prop
  | .leftTag => a.tagAdmits .left | .leftWord => a.wordAdmits .left
  | .rightTag => a.tagAdmits .right | .rightWord => a.wordAdmits .right

/-- An arbitrary reference value for a generation coin. -/
def coin (l : Lane) : l.Coin T W := (a.gen l).tapes[0]'(a.gen l).positive

theorem lane (l : Lane) (A : DPFAdversary (Tag p) (l.Key T W)) (h : a.admits l A) :
    laneAdvantage T W l (a.gen l) A ≤ a.rate := by
  cases l
  · exact a.tag .left A h
  · exact a.word .left A h
  · exact a.tag .right A h
  · exact a.word .right A h

end DPFSecurity

end Shark.Games
