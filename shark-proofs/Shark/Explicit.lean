import Shark.EndToEnd

/-! `packed_epoch_security` with its simulator named. The original statement
    says a simulator exists. Its proof uses `simulate`, the function that runs
    the simulated core on the disclosed indices, uniform label tables and an
    independent tape, and then replays the wire simulators. This file repeats
    that proof with `simulate` in the statement, so that later files can also
    bound its cost. -/
namespace Shark.EndToEnd
open StashDPF (Scheme Tag Word)
open SecurityTheorem (Role)
open PrimitiveBoundary (History Real Simulator Contracts Consistent Admissible tapeLaw schedule)
open ConcreteSecurity (bit)
open EpochBound (NegligibleRate)

private theorem single_key_sum (f : Nat → Rat) (n : Nat) (rate : Rat)
    (bound : ∀ j < n, (f j-f (j+1)).abs ≤ rate) : AppendixB.losses f n ≤ (n : Rat)*rate := by
  induction n with
  | zero => simp [AppendixB.losses]
  | succ n ih =>
    have a := ih (fun i hi => bound i (by omega))
    have b := bound n (by omega)
    simp only [AppendixB.losses,Rat.natCast_add,show ((1 : Nat) : Rat) = 1 from rfl,
      Rat.add_mul,Rat.one_mul]
    exact Rat.le_trans (Rat.add_le_add_right.mpr a) (Rat.add_le_add_left.mpr b)

/-- The simulator `simulate` is indistinguishable from the real epoch. -/
theorem packed_epoch_security_simulate (cfg : Nat → Parameters) (role : Role)
    (inst : ∀ l, Instantiation (cfg l) role)
    (efficient : (∀ l, Trial (cfg l) role) → Prop)
    (slots : ∃ a z : Nat, ∀ l, (cfg l).m ≤ a*(l+1)^z)
    (goldPos : ∀ l, 0 ≤ (inst l).goldError)
    (goldSmall : NegligibleRate (fun l => (inst l).goldError))
    (channelPos : ∀ l, 0 ≤ (inst l).channelError)
    (channelSmall : NegligibleRate (fun l => (inst l).channelError))
    (stream : ∀ t, efficient t → NegligibleRate (fun l => streamAdvantage (cfg l) role (inst l) (t l)))
    (dpf : ∀ t, efficient t → ∃ rate : Nat → Rat, (∀ l, 0 ≤ rate l) ∧ NegligibleRate rate ∧
      ∀ l cs j, j < 4*(cfg l).m →
        let P := (challenges (cfg l) role (inst l) (t l) cs).dpf
        (P j-P (j+1)).abs ≤ rate l)
    (labels : ∀ t, efficient t → ∃ rate : Nat → Rat, NegligibleRate rate ∧
      ∀ l cs, (challenges (cfg l) role (inst l) (t l) cs).label ≤ rate l)
    (collision : NegligibleRate (fun l => collisionTest (cfg l) role (inst l)))
    (range : NegligibleRate (fun l => SecurityTheorem.birthday (cfg l).toParameters)) :
    ∀ t, efficient t → (∀ l, WellFormed (cfg l) role (inst l) (t l)) →
      NegligibleRate (fun l =>
        (realProbability (cfg l) role (inst l) (t l) -
          idealProbability (cfg l) role (inst l) (t l)
            (simulate (cfg l) role (inst l).sim)).abs) := by
  intro t ht wf
  obtain ⟨kd,kpos,knegl,kbound⟩ := dpf t ht
  obtain ⟨tag,tnegl,tbound⟩ := labels t ht
  let multi := fun l => (4*((cfg l).m : Rat))*kd l
  let col := fun l => collisionTest (cfg l) role (inst l)
  let bday := fun l => SecurityTheorem.birthday (cfg l).toParameters
  let total := fun l => multi l + tag l + col l + bday l
  have mnegl : NegligibleRate multi := ConcreteSecurity.polynomial_product _ kd 4 slots kpos knegl
  have small : NegligibleRate total :=
    EpochBound.negligible_transfer _ _ _ (fun _ => Rat.le_refl)
      (EpochBound.negligible_transfer _ _ _ (fun _ => Rat.le_refl)
        (EpochBound.negligible_transfer _ _ _ (fun _ => Rat.le_refl) mnegl tnegl) collision) range
  apply ConcreteSecurity.negligible_lift (fun l => (cfg l).m) (fun l => List (cfg l).Coin)
    (fun l => tapeLaw (inst l).sim.coins (schedule (cfg l).m).length)
    (fun l => coreRisk (cfg l) role (inst l) (t l)) _ _ _ _ total
    (fun l => finite_bound _ _ _ _ (wf l)) slots goldPos goldSmall channelPos channelSmall (stream t ht) _ small
  intro l cs
  rw [coreRisk_eq]
  have kk := single_key_sum _ _ (kd l) (kbound l cs)
  simp only [Rat.natCast_mul] at kk
  have tt := tbound l cs
  change _ ≤ (4*((cfg l).m : Rat))*kd l + tag l + col l + bday l
  exact Rat.add_le_add_right.mpr (Rat.add_le_add_right.mpr
    (Rat.le_trans (Rat.add_le_add_right.mpr kk) (Rat.add_le_add_left.mpr tt)))

end Shark.EndToEnd
