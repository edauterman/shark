import Shark.Epoch

namespace Shark

/-- A finite list containing every value, with duplicates permitted while
building covers by products, functions, and permutations. -/
structure TapeCover (α : Type) where
  values : List α
  complete : ∀ x, x ∈ values

namespace TapeCover

variable {α β : Type}

def fin (n : Nat) : TapeCover (Fin n) :=
  ⟨List.finRange n, List.mem_finRange⟩

def mapOnto (c : TapeCover α) (f : α → β) (h : ∀ y, ∃ x, f x = y) : TapeCover β where
  values := c.values.map f
  complete y := by
    obtain ⟨x, hx⟩ := h y
    exact List.mem_map.mpr ⟨x, c.complete x, hx⟩

def word (b : Nat) : TapeCover (BitVec b) :=
  (fin (2 ^ b)).mapOnto BitVec.ofFin fun x => ⟨x.toFin, rfl⟩

def sum (a : TapeCover α) (b : TapeCover β) : TapeCover (Sum α β) where
  values := a.values.map Sum.inl ++ b.values.map Sum.inr
  complete x := by
    cases x with
    | inl x => exact List.mem_append_left _ (List.mem_map.mpr ⟨x, a.complete x, rfl⟩)
    | inr y => exact List.mem_append_right _ (List.mem_map.mpr ⟨y, b.complete y, rfl⟩)

def prod (a : TapeCover α) (b : TapeCover β) : TapeCover (α × β) where
  values := a.values.flatMap fun x => b.values.map fun y => (x, y)
  complete p := List.mem_flatMap.mpr
    ⟨p.1, a.complete p.1, List.mem_map.mpr ⟨p.2, b.complete p.2, rfl⟩⟩

/-- Enumerate all function tables, including the unique table of length zero. -/
def finFunctions (c : TapeCover β) : (n : Nat) → TapeCover (Fin n → β)
  | 0 => ⟨[Fin.elim0], fun f => by
      have eq : f = Fin.elim0 := funext fun i => i.elim0
      simp [eq]⟩
  | n + 1 => (c.prod (finFunctions c n)).mapOnto
      (fun h i => Fin.cases h.1 h.2 i) fun f => by
        refine ⟨(f 0, fun i => f i.succ), funext ?_⟩
        intro i
        cases i using Fin.cases <;> simp

noncomputable def functions (a : TapeCover α) (b : TapeCover β) : TapeCover (α → β) := by
  let slot (x : α) := Classical.choose (List.get_of_mem (a.complete x))
  exact (finFunctions b a.values.length).mapOnto (fun table x => table (slot x))
    (fun f => ⟨fun i => f (a.values.get i), funext fun x =>
      congrArg f (Classical.choose_spec (List.get_of_mem (a.complete x)))⟩)

/-- Enumerate forward/inverse table pairs and retain those satisfying both
inverse laws. Proof irrelevance identifies records with the same two tables. -/
noncomputable def bijections (a : TapeCover α) (b : TapeCover β) : TapeCover (Iso α β) := by
  classical
  let pairs := (functions a b).prod (functions b a)
  let make (p : (α → β) × (β → α)) : Option (Iso α β) :=
    if h : (∀ x, p.2 (p.1 x) = x) ∧ (∀ y, p.1 (p.2 y) = y) then
      some ⟨p.1, p.2, h.1, h.2⟩
    else none
  refine ⟨pairs.values.filterMap make, fun e => ?_⟩
  apply List.mem_filterMap.mpr
  exact ⟨(e.toFun, e.invFun), pairs.complete _, by simp [make, e.left_inv, e.right_inv]⟩

end TapeCover

/-- All tapes occur exactly once and the experiment has a positive denominator. -/
structure NonemptyEnumeration (α : Type) where
  tapes : List α
  nodup : tapes.Nodup
  complete : ∀ x, x ∈ tapes
  positive : 0 < tapes.length

private theorem exists_pruning (xs : List α) :
    ∃ ys : List α, ys.Nodup ∧ ∀ a, a ∈ ys ↔ a ∈ xs := by
  classical
  induction xs with
  | nil => exact ⟨[], by simp, fun _ => Iff.rfl⟩
  | cons x xs ih =>
    obtain ⟨ys, hy, hh⟩ := ih
    by_cases mem : x ∈ ys
    · refine ⟨ys, hy, fun v => ?_⟩
      rw [List.mem_cons]
      exact ⟨fun h => Or.inr ((hh v).mp h), fun h =>
        h.elim (fun eq => eq ▸ mem) ((hh v).mpr)⟩
    · exact ⟨x :: ys, List.nodup_cons.mpr ⟨mem, hy⟩, fun v => by simp only [List.mem_cons, hh]⟩

noncomputable def TapeCover.enumeration (c : TapeCover α) (witness : α) :
    NonemptyEnumeration α := by
  let tapes := Classical.choose (exists_pruning c.values)
  have h := Classical.choose_spec (exists_pruning c.values)
  have complete (x : α) : x ∈ tapes := (h.2 x).mpr (c.complete x)
  exact ⟨tapes, h.1, complete, List.length_pos_of_mem (complete witness)⟩

/-- Mathematical sample space of the ideal epoch experiment at every parameter
choice. Its product structure gives one equally weighted tape for each pair
of layouts, entire table mask, and sequence of per-request coins. -/
noncomputable def epochEnumeration (n m k b : Nat) : NonemptyEnumeration (EpochTape n m k b) := by
  let addr := TapeCover.sum (TapeCover.fin n) (TapeCover.fin m)
  let layout := addr.bijections addr
  let blocks := TapeCover.word b
  let setup := (layout.prod layout).prod (addr.functions blocks)
  let coins : TapeCover (ShareTape k b) := ((TapeCover.word k).prod (blocks.prod blocks)).mapOnto
    (fun p => ⟨p.1, p.2.1, p.2.2⟩) (fun t => ⟨(t.query, t.split, t.mask), rfl⟩)
  let tape := setup.prod (coins.finFunctions m)
  exact tape.enumeration (((Iso.refl _, Iso.refl _), fun _ => 0), fun _ => ⟨0, 0, 0⟩)

end Shark
