import Shark.EndToEnd

/-! Observer coverage for primitive contracts that cover every bounded payoff.
    An ideal suffix followed by a Boolean observer has acceptance probability
    in [0,1], including after any fixed candidate for the challenged wire. -/
namespace Shark.PrimitiveBoundary

def UnitPayoff (f : A → Rat) : Prop := ∀ a, 0 ≤ f a ∧ f a ≤ 1

private theorem run_unit (K : History m GW TW → Site m → PrimitiveCalls.Law (Wire m GW TW))
    (test : History m GW TW → Rat) (ht : UnitPayoff test) (sites : List (Site m)) :
    UnitPayoff (run K test sites) := by
  induction sites with
  | nil => exact fun h => ht h.reverse
  | cons j rest ih =>
    intro h
    let z := K h j
    let f := fun a => run K test rest (a :: h)
    have lower := z.mean_mono (fun _ => 0) f (fun a => (ih (a :: h)).1)
    have upper := z.mean_mono f (fun _ => 1) (fun a => (ih (a :: h)).2)
    change 0 ≤ z.mean f ∧ z.mean f ≤ 1
    exact ⟨by simpa only [PrimitiveCalls.Law.mean_const] using lower,
      by simpa only [PrimitiveCalls.Law.mean_const] using upper⟩

theorem admissible_of_bounded_tests (S : Simulator m k p w H GW TW Coin)
    (v : Ports m k p w H) (test : History m GW TW → Rat) (ht : UnitPayoff test)
    (gold : ∀ f, UnitPayoff f → goldTests f) (channel : ∀ f, UnitPayoff f → channelTests f)
    (sites : List (Site m)) (h : History m GW TW) :
    Admissible S v test goldTests channelTests sites h := by
  induction sites generalizing h with
  | nil => trivial
  | cons j rest ih =>
    constructor
    · have bounded := run_unit (fun h j => S.coins.map (simStep S v h j)) test ht rest
      cases j with
      | gold g => exact gold _ (fun a => bounded (.gold g a :: h))
      | packet i p => exact channel _ (fun a => bounded (.packet i p a :: h))
    · exact fun a => ih (a :: h)

/-- A nonempty epoch starts with a padding Gold call. Its continuation must
    belong to the supplied Gold test class, even for a constant observer. -/
theorem not_admissible_of_no_gold_tests (S : Simulator m k p w H GW TW Coin)
    (v : Ports m k p w H) (test : History m GW TW → Rat) (positive : 0 < m)
    (noGold : ∀ f : GW → Rat, ¬ goldTests f) (channelTests : (TW → Rat) → Prop) :
    ¬ Admissible S v test goldTests channelTests (schedule m) [] := by
  intro h
  cases m with
  | zero => exact False.elim (Nat.not_lt_zero _ positive)
  | succ m =>
    simp only [schedule,List.finRange_succ,List.map_cons,List.cons_append] at h
    exact noGold _ h.1

end Shark.PrimitiveBoundary

namespace Shark.EndToEnd

open PrimitiveBoundary (Consistent UnitPayoff)

/-- A bounded-payoff Gold and channel contract covers every observer's
    continuation. Only Gold-frame validity and consistency of the collision
    branch remain to establish `WellFormed` for this role and trial. -/
theorem wellFormed_of_bounded_tests (x : Parameters) (r : SecurityTheorem.Role)
    (e : Instantiation x r) (t : Trial x r)
    (gold : ∀ f, UnitPayoff f → e.goldTests f)
    (channel : ∀ f, UnitPayoff f → e.channelTests f)
    (bad : ∀ k a, keyBad x r k = true → Consistent (shareRole r)
      (t.failure k a).frames (ports x r (t.failure k a).view))
    (inputs : ∀ k a j, e.valid j ((frames x r e t k a).gold j)) :
    WellFormed x r e t := by
  refine ⟨bad,inputs,fun k a u => ?_⟩
  apply PrimitiveBoundary.admissible_of_bounded_tests _ _ _ _ gold channel
  intro h
  have bitRange (b : Bool) : 0 ≤ ConcreteSecurity.bit b ∧ ConcreteSecurity.bit b ≤ 1 := by
    cases b <;> decide
  exact bitRange _

/-- In particular, exact ideal kernels may admit every rational-valued test. -/
theorem wellFormed_of_total_tests (x : Parameters) (r : SecurityTheorem.Role)
    (e : Instantiation x r) (t : Trial x r)
    (gold : ∀ f, e.goldTests f) (channel : ∀ f, e.channelTests f)
    (bad : ∀ k a, keyBad x r k = true → Consistent (shareRole r)
      (t.failure k a).frames (ports x r (t.failure k a).view))
    (inputs : ∀ k a j, e.valid j ((frames x r e t k a).gold j)) :
    WellFormed x r e t :=
  wellFormed_of_bounded_tests x r e t (fun f _ => gold f) (fun f _ => channel f) bad inputs

/-- With no admissible Gold tests the coverage premise excludes every trial
    of positive length, since keys, tapes and auxiliary coins are nonempty. -/
theorem not_wellFormed_of_no_gold_tests (x : Parameters) (r : SecurityTheorem.Role)
    (e : Instantiation x r) (t : Trial x r) (positive : 0 < x.m)
    (noGold : ∀ f, ¬ e.goldTests f) : ¬ WellFormed x r e t := by
  intro wf
  let k := e.keys.tapes.get ⟨0,e.keys.positive⟩
  let rc := realCoins x r t
  let sample := rc.tapes.get ⟨0,rc.positive⟩
  exact PrimitiveBoundary.not_admissible_of_no_gold_tests _ _ _ positive noGold _
    (wf.callbacks k sample.1 sample.2)

end Shark.EndToEnd
