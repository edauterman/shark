import Shark.Finite

namespace Shark.Tags

/-! Reduction for the repaired stash-append tag component at one arbitrary
parameter setting. The address sequence uses the correct stash-hit flags.
When tag collisions can change these flags, an implementation needs the
separate bad-event bound in `Shark.Collisions`. Tags may range over the Gold
output subgroup; no uniform ambient-field encoding is assumed here. -/

abbrev Table (n m : Nat) (Tag : Type) := Addr n m → Tag

/-- The two independently keyed functions fill disjoint portions of the
challenge table. A uniform tape over the full key pair chooses independent keys. -/
def keyedTable (stash : K₁ → Fin n → Tag) (pad : K₂ → Fin m → Tag)
    (keys : K₁ × K₂) : Table n m Tag :=
  Sum.elim (stash keys.1) (pad keys.2)

def opened (q : Trace n m) (table : Table n m Tag) (i : Fin m) : Tag :=
  table (accessed q i)

/-- This simulator uses public request slots only. -/
def simulated (table : Table n m Tag) (i : Fin m) : Tag := table (.inr i)

/-- Concrete oracle distinguisher: for its fixed history, request exactly
the labels selected on that history, then run the transcript observer. It
uses at most one challenge-table query per slot. -/
def oracleTest (q : Trace n m) (test : R → (Fin m → Tag) → Bool)
    (r : R) (table : Table n m Tag) : Bool := test r (opened q table)

theorem random_table_simulates (q : Trace n m) :
    UniformEquivalent (opened (Tag := Tag) q) (simulated (n := n) (m := m)) :=
  ⟨Iso.precompFun (slotPerm q), fun _ => rfl⟩

/-- Equal weight for each pair of game and observer tapes. Each game uses
its own sample-space size, even when the key and function spaces differ. -/
def acceptProbability (game : NonemptyEnumeration A) (coins : NonemptyEnumeration R)
    (sample : A → V) (test : R → V → Bool) : Rat :=
  let accepts := (coins.tapes.map fun r =>
    game.tapes.countP fun a => test r (sample a)).sum
  (accepts : Rat) / ((game.tapes.length * coins.tapes.length : Nat) : Rat)

/-- Enumerate the full random-function space, including tables with output
collisions. Each table appears exactly once. -/
noncomputable def allTables (n m : Nat) (tags : NonemptyEnumeration Tag) :
    NonemptyEnumeration (Table n m Tag) :=
  let addrs := (TapeCover.fin n).sum (TapeCover.fin m)
  let pool : TapeCover Tag := ⟨tags.tapes, tags.complete⟩
  (addrs.functions pool).enumeration (fun _ => tags.tapes[0]'tags.positive)

/-- Exact normalized advantage against the slot simulator equals the
two-key PRF advantage of `oracleTest` against a uniform random function.
This is an equality for every randomized Boolean observer and finite key
and tag spaces. Security of the particular PRF remains the assumption. -/
theorem append_advantage_eq_prf (stash : K₁ → Fin n → Tag) (pad : K₂ → Fin m → Tag)
    (keys : NonemptyEnumeration (K₁ × K₂)) (tags : NonemptyEnumeration Tag)
    (coins : NonemptyEnumeration R) (q : Trace n m) (test : R → (Fin m → Tag) → Bool) :
    (acceptProbability keys coins (fun key => opened q (keyedTable stash pad key)) test -
     acceptProbability (allTables n m tags) coins simulated test).abs =
    (acceptProbability keys coins (keyedTable stash pad) (oracleTest q test) -
     acceptProbability (allTables n m tags) coins id (oracleTest q test)).abs := by
  let tables := allTables n m tags
  have perCoin (r : R) := (random_table_simulates (Tag := Tag) q).eventCount_eq
    tables.tapes tables.tapes tables.nodup tables.nodup tables.complete tables.complete (test r)
  change (_ - acceptProbability tables coins simulated test).abs =
    (_ - acceptProbability tables coins id (oracleTest q test)).abs
  simp only [acceptProbability, oracleTest, id_eq, perCoin]

end Shark.Tags
