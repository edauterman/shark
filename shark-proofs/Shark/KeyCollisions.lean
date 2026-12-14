import Shark.TagSetup

namespace Shark.KeyCollisions
open TagSetup

def unitCoins : NonemptyEnumeration Unit := ⟨[()], by simp, by simp, by decide⟩

/-- An ordinary table-oracle adversary outputs just the collision predicate.
This adversary also bounds failures of the dealer's real DB table: it needs
no copy of the secret key to recognize a colliding table. -/
theorem keyed (keys : NonemptyEnumeration K) (random : NonemptyEnumeration A)
    (expand : K → A) (bad : A → Bool) :
    badProbability keys (bad ∘ expand) ≤
      tableAdvantage keys random unitCoins expand (fun _ t => bad t) + badProbability random bad := by
  unfold tableAdvantage Tags.acceptProbability badProbability
  simp only [unitCoins,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
    List.length_cons,List.length_nil,Nat.zero_add,Nat.mul_one,id_eq,Function.comp_def]
  have h (x y : Rat) : x ≤ (x-y).abs + y := by unfold Rat.abs; split <;> grind only
  exact h _ _

theorem union_bound (e : NonemptyEnumeration A) (b c : A → Bool) :
    badProbability e (fun a => b a || c a) ≤ badProbability e b + badProbability e c := by
  have union (xs : List A) : xs.countP (fun a => b a || c a) ≤ xs.countP b + xs.countP c := by
    induction xs with
    | nil => simp
    | cons x xs ih => cases hb : b x <;> cases hc : c x <;> simp [hb,hc] <;> omega
  have bound : (e.tapes.countP (fun a => b a || c a) : Rat) ≤
      e.tapes.countP b + (e.tapes.countP c : Rat) := by exact_mod_cast union e.tapes
  have pos : (0 : Rat) < e.tapes.length := by exact_mod_cast e.positive
  unfold badProbability
  simp only [Rat.div_def, ← Rat.add_mul]
  exact Rat.mul_le_mul_of_nonneg_right bound (Rat.le_of_lt (Rat.inv_pos.mpr pos))

variable [DecidableEq G]
def eitherTable (a : DataTape n m G) := collides a.1.1 || collides a.1.2

theorem keyed_tables (keys : NonemptyEnumeration K) (random : NonemptyEnumeration (DataTape n m G))
    (alphabet : NonemptyEnumeration G) (expand : K → DataTape n m G) :
    badProbability keys (eitherTable ∘ expand) ≤
      tableAdvantage keys random unitCoins expand (fun _ => eitherTable) +
        2 * birthdayRate (n+m) alphabet.tapes.length := by
  have h := keyed keys random expand eitherTable
  have u := union_bound random (fun t => collides t.1.1) (fun t => collides t.1.2)
  change badProbability random eitherTable ≤ _ at u
  have s := data_stash_collision random alphabet
  have d := data_db_collision random alphabet
  grind only

end Shark.KeyCollisions
