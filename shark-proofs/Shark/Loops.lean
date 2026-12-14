import Shark.Compile
import Shark.Efficiency

/-! Loop forms of the model's recursive functions. Each lemma restates a
    function as a loop over a fixed list with a running value, which is the
    shape a circuit can follow. None of them changes what is computed. -/
namespace Shark.Circuits
open Tags (Table)

theorem any_foldr {α : Type} (L : List α) (p : α → Bool) :
    L.any p = L.foldr (fun a r => p a || r) false := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [List.any_cons, ih]

theorem all_foldr {α : Type} (L : List α) (p : α → Bool) :
    L.all p = L.foldr (fun a r => p a && r) true := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [List.all_cons, ih]

theorem find_foldr {α : Type} (L : List α) (p : α → Bool) :
    L.find? p = L.foldr (fun a r => bif p a then some a else r) none := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.find?_cons, List.foldr_cons, ih]
    cases p x <;> rfl

private theorem any_congr' {α : Type} (L : List α) (f g : α → Bool) (h : ∀ a ∈ L, f a = g a) :
    L.any f = L.any g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.any_cons]
    rw [h x (List.mem_cons_self ..), ih fun a ha => h a (List.mem_cons_of_mem _ ha)]

/-! ### Pairs, for the duplicate check -/

/-- All ordered pairs of positions of a list, earlier element first. -/
def pairsOf {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ pairsOf xs

theorem pairsOf_length {α : Type} (L : List α) : (pairsOf L).length ≤ L.length * L.length := by
  induction L with
  | nil => simp [pairsOf]
  | cons x xs ih =>
    simp only [pairsOf, List.length_append, List.length_map, List.length_cons]
    have e : (xs.length + 1) * (xs.length + 1) = xs.length * xs.length + xs.length + xs.length + 1 := by
      simp only [Nat.add_mul, Nat.mul_add]; omega
    omega

instance {v : Nat → Nat} {α : Type} {L : List α} {P : Poly} [h : LenLe v L P] :
    LenLe v (pairsOf L) (P.mul P) :=
  ⟨Nat.le_trans (pairsOf_length L) (Nat.mul_le_mul h.le h.le)⟩

theorem pairsOf_map {α β : Type} (f : α → β) (L : List α) :
    pairsOf (L.map f) = (pairsOf L).map (fun p => (f p.1, f p.2)) := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [pairsOf, ih, List.map_map, Function.comp_def]

theorem any_pairs {β : Type} [DecidableEq β] (L : List β) :
    (pairsOf L).any (fun p => p.1 == p.2) = decide (¬ L.Nodup) := by
  induction L with
  | nil => simp [pairsOf]
  | cons x xs ih =>
    simp only [pairsOf, List.any_append, List.any_map, ih, List.nodup_cons, Function.comp_def]
    by_cases hx : x ∈ xs
    · have : xs.any (fun y => x == y) = true :=
        List.any_eq_true.mpr ⟨x, hx, by simp⟩
      simp [this, hx]
    · have : xs.any (fun y => x == y) = false := by
        apply List.any_eq_false.mpr
        intro y hy h
        have e : x = y := by simpa using h
        exact hx (e ▸ hy)
      simp [this, hx]

/-- The duplicate check on a label table as one loop over pairs of addresses. -/
theorem collides_foldr {T : Type} [DecidableEq T] (f : Table n m T) :
    TagSetup.collides f =
      (pairsOf (TagSetup.addresses n m)).foldr (fun p acc => (f p.1 == f p.2) || acc) false := by
  rw [TagSetup.collides, ← any_pairs, pairsOf_map, List.any_map, any_foldr]
  rfl

/-! ### Reading a table at a computed address -/

/-- A read at an address held on a wire compares the wire with each address. -/
theorem addr_elim {B : Type} (o : Option (Addr n m)) (d : B) (f : Addr n m → B) :
    o.elim d f =
      (TagSetup.addresses n m).foldr (fun a r => bif decide (o = some a) then f a else r) d := by
  cases o with
  | none =>
    have key : ∀ L : List (Addr n m),
        L.foldr (fun a r => bif decide ((none : Option (Addr n m)) = some a) then f a else r) d = d := by
      intro L
      induction L with
      | nil => rfl
      | cons a as ih =>
        rw [List.foldr_cons, ih]
        simp
    exact (key _).symm
  | some x =>
    have key : ∀ L : List (Addr n m), x ∈ L →
        L.foldr (fun a r => bif decide (some x = some a) then f a else r) d = f x := by
      intro L
      induction L with
      | nil => intro h; exact absurd h List.not_mem_nil
      | cons a as ih =>
        intro h
        rw [List.foldr_cons]
        by_cases e : x = a
        · subst e; simp
        · rcases List.mem_cons.mp h with h' | h'
          · exact absurd h' e
          · rw [ih h']
            simp [e]
    exact (key _ (TagSetup.mem_addresses x)).symm

end Shark.Circuits

/-! ### The stash-hit pass -/
namespace Shark.TagSetup
open Tags Circuits

variable {T : Type} [DecidableEq T] {n m : Nat}

theorem any_prior (i : Fin m) (f : Fin m → Bool) :
    (List.finRange i.val).any (fun j => f ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) =
      (GetCorrect.prior i).any f := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, GetCorrect.mem_prior, List.mem_finRange, true_and]
  constructor
  · rintro ⟨j, h⟩
    exact ⟨⟨j.val, Nat.lt_trans j.isLt i.isLt⟩, j.isLt, h⟩
  · rintro ⟨j, hj, h⟩
    exact ⟨⟨j.val, hj⟩, h⟩

theorem selected_prior (stash : Table n m T) (q : Trace n m) (i : Fin m) :
    selected stash q i =
      if (GetCorrect.prior i).any (fun j => stash (selected stash q j) == stash (.inl (q i)))
      then .inr i else .inl (q i) := by
  rw [selected.eq_1, any_prior i (fun j => stash (selected stash q j) == stash (.inl (q i)))]

/-- Does a label appended in an earlier slot equal the target? -/
def hitAt (tags : Fin m → T) (target : T) (i : Fin m) : Bool :=
  (GetCorrect.prior i).any fun j => tags j == target

/-- Slot `i` of the pass: given the labels appended so far, decide whether the
    request hits the stash and record the label it appends. -/
def passStep (stash : Table n m T) (q : Trace n m) (i : Fin m) (tags : Fin m → T) : Fin m → T :=
  let target := stash (.inl (q i))
  let new := bif hitAt tags target i then stash (.inr i) else target
  fun j => if j = i then new else tags j

/-- The label each slot appends to the stash, by one forward pass. -/
def appended (stash : Table n m T) (q : Trace n m) : Fin m → T :=
  (List.finRange m).reverse.foldr (passStep stash q) (fun j => stash (.inl (q j)))

private theorem pass_spec (stash : Table n m T) (q : Trace n m) (init : Fin m → T) :
    ∀ L : List (Fin m), L.Pairwise (fun a b => b < a) →
      (∀ a ∈ L, ∀ b : Fin m, b < a → b ∈ L) →
      ∀ j ∈ L, L.foldr (passStep stash q) init j = stash (selected stash q j)
  | [], _, _, j, hj => absurd hj List.not_mem_nil
  | i :: rest, desc, closed, j, hj => by
    have desc' := List.pairwise_cons.mp desc
    have closed' : ∀ a ∈ rest, ∀ b : Fin m, b < a → b ∈ rest := by
      intro a ha b hb
      rcases List.mem_cons.mp (closed a (List.mem_cons_of_mem _ ha) b hb) with e | h
      · have lt : a < i := desc'.1 a ha
        exact absurd (e ▸ hb) (Fin.lt_asymm lt)
      · exact h
    have ih := pass_spec stash q init rest desc'.2 closed'
    simp only [List.foldr_cons, passStep]
    by_cases e : j = i
    · subst e
      simp only [↓reduceIte]
      rw [selected_prior stash q j]
      have same : hitAt (rest.foldr (passStep stash q) init) (stash (.inl (q j))) j =
          (GetCorrect.prior j).any (fun k => stash (selected stash q k) == stash (.inl (q j))) := by
        apply any_congr'
        intro k hk
        have lt : k < j := (GetCorrect.mem_prior k j).mp hk
        have mem : k ∈ rest := by
          rcases List.mem_cons.mp (closed j (List.mem_cons_self ..) k lt) with e | h
          · exact absurd (e ▸ lt) (Fin.lt_irrefl _)
          · exact h
        rw [ih k mem]
      rw [same]
      generalize (GetCorrect.prior j).any _ = b
      cases b <;> rfl
    · simp only [e, ↓reduceIte]
      rcases List.mem_cons.mp hj with h | h
      · exact absurd h e
      · exact ih j h

theorem appended_eq (stash : Table n m T) (q : Trace n m) (j : Fin m) :
    appended stash q j = stash (selected stash q j) := by
  apply pass_spec stash q _ (List.finRange m).reverse
  · exact List.pairwise_reverse.mpr (List.pairwise_lt_finRange m)
  · intro a _ b _
    exact List.mem_reverse.mpr (List.mem_finRange b)
  · exact List.mem_reverse.mpr (List.mem_finRange j)

/-- Anything read at the selected address is one of two fixed reads, chosen
    by the slot's hit bit. -/
theorem selected_apply {B : Type} (stash : Table n m T) (q : Trace n m) (g : Addr n m → B)
    (i : Fin m) :
    g (selected stash q i) =
      bif hitAt (appended stash q) (stash (.inl (q i))) i then g (.inr i) else g (.inl (q i)) := by
  have h : hitAt (appended stash q) (stash (.inl (q i))) i =
      (GetCorrect.prior i).any (fun j => stash (selected stash q j) == stash (.inl (q i))) := by
    unfold hitAt
    simp only [appended_eq]
  rw [h, selected_prior stash q i]
  generalize (GetCorrect.prior i).any _ = b
  cases b <;> rfl

/-- The data server's label view with the stash hits computed by one pass. -/
theorem dataReal_eq (q : Trace n m) (t : DataTape n m T) : dataReal q t =
    (let tags := wire (appended t.1.2 q)
     ⟨physicalTable t.1.1 t.2, wire fun i =>
        let d := bif hitAt tags (t.1.2 (.inl (q i))) i then t.1.1 (.inr i) else t.1.1 (.inl (q i))
        (d, lookup (physicalTable t.1.1 t.2) d, tags i)⟩) := by
  obtain ⟨⟨db, stash⟩, p⟩ := t
  simp only [dataReal, wire]
  congr 1
  funext i
  rw [← selected_apply stash q db i, appended_eq]

theorem dealerReal_eq (db : K → Table n m T) (q : Trace n m) (t : DealerTape n m T K) :
    dealerReal db q t =
      ⟨t.1.1, t.1.2, physicalTable (db t.1.1) t.1.2, wire (appended t.2 q)⟩ := by
  simp only [dealerReal, wire]
  congr 1
  funext i
  exact (appended_eq _ _ _).symm

end Shark.TagSetup

/-! ### Replaying the wire simulators -/
namespace Shark.PrimitiveBoundary
open Circuits

theorem decodeSites_foldl (S : Simulator m k p w H GW TW Coin) (v : Ports m k p w H) :
    ∀ (xs : List (Site m)) (h : History m GW TW) (cs : List Coin),
      decodeSites S v xs h cs =
        ((xs.zip cs).foldl (fun h jc => simStep S v h jc.1 jc.2 :: h) h).reverse
  | [], h, cs => by simp [decodeSites]
  | j :: rest, h, [] => by simp [decodeSites]
  | j :: rest, h, c :: cs => by
    simp only [decodeSites, List.zip_cons_cons, List.foldl_cons]
    exact decodeSites_foldl S v rest _ cs

/-- The simulated transcript as a loop over the fixed schedule and coins. -/
theorem decode_foldr (S : Simulator m k p w H GW TW Coin) (v : Ports m k p w H) (cs : List Coin) :
    decode S v cs =
      (((schedule m).zip cs).reverse.foldr (fun jc h => simStep S v h jc.1 jc.2 :: h) []).reverse := by
  rw [decode, decodeSites_foldl, List.foldl_eq_foldr_reverse]

theorem schedule_length (m : Nat) : (schedule m).length = 7 * m := by
  have six : ∀ a : Fin m, (getSites a).length = 6 := fun _ => rfl
  have sumc : ∀ L : List (Fin m), (L.map fun _ => 6).sum = 6 * L.length := by
    intro L
    induction L with
    | nil => rfl
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.length_cons]
      omega
  simp only [schedule, List.length_append, List.length_map, List.length_finRange,
    List.length_flatMap, six, sumc]
  omega

end Shark.PrimitiveBoundary
