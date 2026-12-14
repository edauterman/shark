import Shark.Experiment

/-! The real protocol's stash histories fit the public list width.

    The scan at request `i` takes its rows from earlier requests. The
    bound is pointwise in the keys, coins and trace, including executions
    with collisions. Padding to `m` optional rows preserves the whole list. -/
namespace Shark.Protocol
open StashDPF (LocalRow Party WireView)
open Circuits (Shape)
open Nand (BitLayout)
open SecurityTheorem (Role)
open PrimitiveCalls (Law)

namespace History
variable {α : Type} {m : Nat}

/-- The optional entries used by `Shape (List α)` at list width `m`. -/
def padded (m : Nat) (xs : List α) : Fin m → Option α :=
  fun i => xs[i.val]?

theorem eq_of_getElem?_eq {xs ys : List α} (hx : xs.length ≤ m) (hy : ys.length ≤ m)
    (eq : ∀ i : Fin m, xs[i.val]? = ys[i.val]?) : xs = ys := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < m
  · exact eq ⟨i, hi⟩
  · have h := Nat.le_of_not_lt hi
    rw [List.getElem?_eq_none (Nat.le_trans hx h), List.getElem?_eq_none (Nat.le_trans hy h)]

/-- Read the padded slots in order up to the first absent row. -/
def recover : {m : Nat} → (Fin m → Option α) → List α
  | 0, _ => []
  | m+1, t => match t 0 with
    | none => []
    | some x => x :: recover (fun i : Fin m => t i.succ)

theorem recover_padded {xs : List α} (h : xs.length ≤ m) : recover (padded m xs) = xs := by
  induction m generalizing xs with
  | zero => simp_all [recover]
  | succ m ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      change x :: recover (padded m xs) = x :: xs
      exact congrArg (List.cons x) (ih (Nat.le_of_succ_le_succ h))

variable {M : Model}

/-- Every stash list of a role view. `none` selects the first word of
    the block and `some j` selects one of the remaining words. -/
def rows : (r : Role) → Full M r → Option (Fin M.d) → Fin M.m → List (LocalRow M.p M.w)
  | .data _, v, none, i => (v.1.2.2 i).lookup.rows
  | .data _, v, some j, i => ((v.2 j).2 i).scan.rows
  | .dealer, v, none, i => (v.2.1.2.2 i).2.2.1.rows
  | .dealer, v, some j, i => ((v.2.2 j).2 i).2.1.rows

theorem scan_length (k : Keys M) (s : Seeds M) (c : Coins M) (q : Trace M.n M.m)
    (party : Party) (L : Lane M) (i : Fin M.m) :
    (scan k s c q party L i).rows.length ≤ M.m := by
  change (StashDPF.localRows party (stash k s c q L i)).length ≤ M.m
  simp only [StashDPF.localRows, stash, List.length_map]
  simpa only [GetCorrect.prior, List.length_finRange] using
    List.length_filter_le (fun j : Fin M.m => decide (j < i)) (List.finRange M.m)

theorem view_length (kv : KeyValue M) (r : Role) (k : Keys M) (s : Seeds M)
    (c : Coins M) (q : Trace M.n M.m) (C : Fin M.m → Bool) (j : Option (Fin M.d)) (i : Fin M.m) :
    (rows r (view kv r k s c q C).2 j i).length ≤ M.m := by
  cases r with
  | data side =>
    cases j with
    | none => exact scan_length k s c q (AppendixB.party side) (firstLane s c) i
    | some j => exact scan_length k s c q (AppendixB.party side) (extraLane s c j) i
  | dealer =>
    cases j with
    | none => exact scan_length k s c q .dealer (firstLane s c) i
    | some j => exact scan_length k s c q .dealer (extraLane s c j) i

theorem recover_view (kv : KeyValue M) (r : Role) (k : Keys M) (s : Seeds M)
    (c : Coins M) (q : Trace M.n M.m) (C : Fin M.m → Bool) (j : Option (Fin M.d)) (i : Fin M.m) :
    let xs := rows r (view kv r k s c q C).2 j i
    recover (padded M.m xs) = xs :=
  recover_padded (view_length kv r k s c q C j i)

/-- Applies in particular to the independent setup experiment by taking
    `run` to be its distribution of seeds, keys and coins. -/
theorem sample_length (kv : KeyValue M) (r : Role) (run : Law (Seeds M × Keys M × Coins M))
    (q : Trace M.n M.m) (C : Fin M.m → Bool) {v : Channels.Known M.Seed × Full M r}
    (hv : v ∈ (run.map fun u => view kv r u.2.1 u.1 u.2.2 q C).samples)
    (j : Option (Fin M.d)) (i : Fin M.m) : (rows r v.2 j i).length ≤ M.m := by
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
  exact view_length kv r u.2.1 u.1 u.2.2 q C j i

end History

/-- The selected Boolean reads distinguish any two values. -/
def Separates (l : BitLayout) (A : Type) [Shape A] : Prop :=
  ∀ x y : A, (∀ p, Shape.reads l p → p x = p y) → x = y

namespace Separates
variable {l : BitLayout}

theorem prod {A B : Type} [Shape A] [Shape B]
    (ha : Separates l A) (hb : Separates l B) : Separates l (A × B) := by
  intro x y h
  exact Prod.ext (ha x.1 y.1 fun p hp => h (fun z => p z.1) (.inl ⟨p, hp, rfl⟩))
    (hb x.2 y.2 fun p hp => h (fun z => p z.2) (.inr ⟨p, hp, rfl⟩))

theorem fin (n : Nat) : Separates l (Fin n) := by
  intro x y h
  by_cases hi : n ≤ l.maxIndex
  · have e := h (fun z => decide (z = y)) (by
      simp only [Shape.reads, ite_eq_left hi]
      exact ⟨y, rfl⟩)
    simpa using e
  · apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hb : i < n.log2 + 1
    · exact h (fun z => z.val.testBit i) (by
        simp only [Shape.reads, ite_eq_right hi]
        exact ⟨⟨i, hb⟩, rfl⟩)
    · have hn : n < 2 ^ i := Nat.lt_of_lt_of_le Nat.lt_log2_self
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hb))
      rw [Nat.testBit_lt_two_pow (Nat.lt_trans x.isLt hn),
        Nat.testBit_lt_two_pow (Nat.lt_trans y.isLt hn)]

theorem word (w : Nat) : Separates l (BitVec w) := by
  intro x y h
  exact BitVec.eq_of_getLsbD_eq fun i hi => h (fun z => z.getLsbD i) ⟨⟨i, hi⟩, rfl⟩

end Separates

namespace History
variable {M : Model}
section
variable (l : BitLayout)

private theorem slot_reads (p w : Nat) : Separates l (Option (LocalRow p w)) := by
  intro x y h
  have present := h Option.isSome (.inl ⟨rfl, rfl⟩)
  cases x <;> cases y
  · rfl
  · contradiction
  · contradiction
  · apply congrArg some
    apply Separates.prod (Separates.fin (p+1)) (Separates.prod (Separates.word w) (Separates.word w))
    exact fun g hg => h (fun z => z.elim false g) (.inr ⟨g, hg, rfl⟩)

/-- Agreement on the actual shape's Boolean reads implies equality of
    bounded stash histories, with either tag representation. -/
theorem eq_of_reads {p w : Nat} {xs ys : List (LocalRow p w)}
    (hx : xs.length ≤ l.maxList) (hy : ys.length ≤ l.maxList)
    (same : ∀ g, Shape.reads l g → g xs = g ys) : xs = ys := by
  apply eq_of_getElem?_eq hx hy
  intro i
  exact slot_reads l p w _ _ fun g hg =>
    same (fun zs => g zs[i.val]?) ⟨i, g, hg, rfl⟩
end

section
variable {l : BitLayout} {A B : Type} [Shape A] [Shape B] {g : A → Bool}

private theorem fst (h : Shape.reads l g) : Shape.reads l (fun t : A × B => g t.1) :=
  .inl ⟨g, h, rfl⟩

private theorem snd (h : Shape.reads l g) : Shape.reads l (fun t : B × A => g t.2) :=
  .inr ⟨g, h, rfl⟩

private theorem app {I : Type} (i : I) (h : Shape.reads l g) :
    Shape.reads l (fun t : I → A => g (t i)) :=
  ⟨i, g, h, rfl⟩
end

variable {l : BitLayout}

/-- Each list read is an actual bit of the corresponding full role view. -/
theorem rows_read (r : Role) (j : Option (Fin M.d)) (i : Fin M.m)
    {g : List (LocalRow M.p M.w) → Bool} (hg : Shape.reads l g) :
    Shape.reads l (fun v : Channels.Known M.Seed × Full M r => g (rows r v.2 j i)) := by
  have wire : Shape.reads l (fun v : WireView M.tagDPF M.wordDPF => g v.rows) :=
    ⟨fun t => g t.2.2.1, snd (snd (fst hg)), rfl⟩
  cases r with
  | data side =>
    cases j with
    | none =>
      have slot : Shape.reads l (fun v : AppendixB.DataSlot M.tagDPF M.wordDPF M.k =>
          g v.lookup.rows) :=
        ⟨fun t => g t.2.2.2.2.2.1.rows, snd (snd (snd (snd (snd (fst wire))))), rfl⟩
      exact snd (fst (snd (snd (app i slot))))
    | some j =>
      have slot : Shape.reads l (fun v : VectorEpoch.Slot M.tagDPF M.wordDPF M.k =>
          g v.scan.rows) :=
        ⟨fun t => g t.2.1.rows, snd (fst wire), rfl⟩
      exact snd (snd (app j (snd (app i slot))))
  | dealer =>
    cases j with
    | none => exact snd (snd (fst (snd (snd (app i (snd (snd (fst wire))))))))
    | some j => exact snd (snd (snd (app j (snd (app i (snd (fst wire)))))))

/-- Two full views agreeing on every bit agree on each bounded stash
    history. `sample_length` supplies the bounds for any two real samples
    when the public list width is `M.m`. -/
theorem rows_eq_of_view_reads (r : Role) (j : Option (Fin M.d)) (i : Fin M.m)
    {u v : Channels.Known M.Seed × Full M r}
    (hu : (rows r u.2 j i).length ≤ l.maxList) (hv : (rows r v.2 j i).length ≤ l.maxList)
    (same : ∀ g, Shape.reads l g → g u = g v) :
    rows r u.2 j i = rows r v.2 j i :=
  eq_of_reads l hu hv (fun _ hg => same _ (rows_read r j i hg))

end History
end Shark.Protocol
