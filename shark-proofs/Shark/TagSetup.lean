import Shark.Tags
import Shark.Collisions

/-! Label setup and openings for one fixed-history epoch. The PRF range
    is an arbitrary finite tag type (for raw Gold, the output subgroup).
    Sampling a uniform function table permits collisions. -/
namespace Shark.TagSetup

open Tags

variable {V : Type}

/-- Scan the rows actually appended before slot `i`. A matching stash label
    causes a dummy database read, even if the match was a collision. -/
def selected [DecidableEq T] (stash : Table n m T) (q : Trace n m) (i : Fin m) : Addr n m :=
  if (List.finRange i.val).any (fun j =>
      stash (selected stash q ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) == stash (.inl (q i))) then
    .inr i else .inl (q i)
termination_by i.val

/-- A single forward scan for the reduction's oracle test. The prefix is
    computed once, so each new slot scans at most `m` previous rows even
    when the oracle supplied a table with collisions. -/
def scan [DecidableEq T] (stash : Table n m T) (q : Trace n m) :
    (k : Nat) → k ≤ m → List (Addr n m)
  | 0, _ => []
  | k+1, hk =>
    let prior := scan stash q k (by omega)
    let i : Fin m := ⟨k, hk⟩
    let target := stash (.inl (q i))
    prior ++ [if prior.any (fun a => stash a == target) then .inr i else .inl (q i)]

theorem scan_eq [DecidableEq T] (stash : Table n m T) (q : Trace n m) (k : Nat) (hk : k ≤ m) :
    scan stash q k hk =
      (List.finRange k).map (fun j => selected stash q ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [scan, ih, List.finRange_succ_last]
    simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, List.any_map]
    congr 2
    rw [selected.eq_1]
    rfl

theorem selected_eq [DecidableEq T] (stash : Table n m T) (inj : Function.Injective stash)
    (q : Trace n m) (i : Fin m) : selected stash q i = accessed q i := by
  induction i using (measure (fun j : Fin m => j.val)).wf.induction with
  | h i ih =>
    rw [selected.eq_1]
    split
    next hit =>
      obtain ⟨j, _, hj⟩ := List.any_eq_true.mp hit
      let prior : Fin m := ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩
      have eq : stash (selected stash q prior) = stash (.inl (q i)) := by simpa using hj
      rw [ih prior j.isLt] at eq
      obtain ⟨k, hk, same⟩ := (accessed_real_before_iff q i).mp ⟨prior, j.isLt, inj eq⟩
      exact (accessed_of_repeat q i fun first => first k hk same).symm
    next miss =>
      apply (accessed_of_first q i _).symm
      intro j hj same
      obtain ⟨k, hk, found⟩ := (accessed_real_before_iff q i).mpr ⟨j, hj, same⟩
      apply miss
      apply List.any_eq_true.mpr
      refine ⟨⟨k.val, hk⟩, List.mem_finRange _, ?_⟩
      change (stash (selected stash q k) == stash (.inl (q i))) = true
      simp only [ih k hk, found, beq_self_eq_true]

def addresses (n m : Nat) : List (Addr n m) :=
  (List.finRange n).map Sum.inl ++ (List.finRange m).map Sum.inr

theorem mem_addresses (x : Addr n m) : x ∈ addresses n m := by
  cases x <;> simp [addresses]

/-- The setup message sent to a data server lists labels in physical order. -/
def physicalTable (db : Table n m T) (p : Layout n m) : Table n m T :=
  fun pos => db (p.invFun pos)

/-- Resolve an opened label in that public table. With duplicate labels
    a deterministic first row wins. -/
def lookup [DecidableEq T] (physical : Table n m T) (target : T) : Option (Addr n m) :=
  (addresses n m).find? fun pos => physical pos == target

theorem lookup_correct [DecidableEq T] (db : Table n m T) (inj : Function.Injective db)
    (p : Layout n m) (a : Addr n m) :
    lookup (physicalTable db p) (db a) = some (p.toFun a) := by
  cases h : lookup (physicalTable db p) (db a) with
  | none =>
    have absent := List.find?_eq_none.mp h (p.toFun a) (mem_addresses _)
    simp [physicalTable, p.left_inv] at absent
  | some pos =>
    have eq := List.find?_some (p := fun b => physicalTable db p b == db a) h
    have same : p.invFun pos = a := inj (by simpa [physicalTable] using eq)
    exact congrArg some (p.right_inv pos ▸ congrArg p.toFun same)

structure DataView (n m : Nat) (T : Type) where
  publicTags : Table n m T
  /-- The opened DB tag, its actual row, and the appended stash label. -/
  requests : Fin m → T × Option (Addr n m) × T

abbrev DataTape (n m : Nat) (T : Type) := (Table n m T × Table n m T) × Layout n m

def dataReal [DecidableEq T] (q : Trace n m) (t : DataTape n m T) : DataView n m T :=
  let (db, stash) := t.1
  let physical := physicalTable db t.2
  ⟨physical, fun i =>
    let a := selected stash q i
    (db a, lookup physical (db a), stash a)⟩

/-- Generate each event from a public slot, including the actual table lookup.
    Running the same lookup also preserves correlations on DB collisions. -/
def dataSim [DecidableEq T] (t : DataTape n m T) : DataView n m T :=
  let (db, stash) := t.1
  let physical := physicalTable db t.2
  ⟨physical, fun i => (db (.inr i), lookup physical (db (.inr i)), stash (.inr i))⟩

def dataChange (q : Trace n m) : Iso (DataTape n m T) (DataTape n m T) :=
  ((Iso.precompFun (slotPerm q)).prod (Iso.precompFun (slotPerm q))).prod
    (Iso.precompPerm (slotPerm q))

private theorem physical_preserved (q : Trace n m) (t : DataTape n m T) :
    physicalTable ((dataChange q).toFun t).1.1 ((dataChange q).toFun t).2 =
      physicalTable t.1.1 t.2 := by
  funext pos
  exact congrArg t.1.1 ((slotPerm q).right_inv (t.2.invFun pos))

theorem data_agrees [DecidableEq T] (q : Trace n m) (t : DataTape n m T)
    (good : Function.Injective t.1.2) :
    dataSim ((dataChange q).toFun t) = dataReal q t := by
  simp only [dataSim, dataReal, physical_preserved, selected_eq _ good]
  rfl

structure DealerView (n m : Nat) (T Key : Type) where
  dbKey : Key
  layout : Layout n m
  publicTags : Table n m T
  appended : Fin m → T

abbrev DealerTape (n m : Nat) (T Key : Type) := (Key × Layout n m) × Table n m T

def dealerReal [DecidableEq T] (db : K → Table n m T) (q : Trace n m)
    (t : DealerTape n m T K) : DealerView n m T K :=
  ⟨t.1.1, t.1.2, physicalTable (db t.1.1) t.1.2, fun i => t.2 (selected t.2 q i)⟩

def dealerSim (db : K → Table n m T) (t : DealerTape n m T K) : DealerView n m T K :=
  ⟨t.1.1, t.1.2, physicalTable (db t.1.1) t.1.2, fun i => t.2 (.inr i)⟩

def dealerChange (q : Trace n m) : Iso (DealerTape n m T K) (DealerTape n m T K) :=
  (Iso.refl _).prod (Iso.precompFun (slotPerm q))

theorem dealer_agrees [DecidableEq T] (db : K → Table n m T) (q : Trace n m)
    (t : DealerTape n m T K) (good : Function.Injective t.2) :
    dealerSim db ((dealerChange q).toFun t) = dealerReal db q t := by
  simp only [dealerSim, dealerReal, selected_eq _ good]
  rfl

/-- Actual finite collision predicate for the combined stash and padding table. -/
def collides [DecidableEq T] (f : Table n m T) : Bool :=
  decide (¬ ((addresses n m).map f).Nodup)

theorem injective_of_no_collision [DecidableEq T] (f : Table n m T)
    (h : collides f = false) : Function.Injective f := by
  have nodup : ((addresses n m).map f).Nodup := by simpa [collides] using h
  intro a b eq
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (mem_addresses a)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (mem_addresses b)
  have hget : ∀ k (hk : k < (addresses n m).length),
      ((addresses n m).map f)[k]'(by simpa using hk) = f (addresses n m)[k] := by simp
  rw [← hget i hi, ← hget j hj] at eq
  obtain rfl := nodup.getElem_inj.mp eq
  rfl

def dataKeys (db : D → Table n m T) (stash : K → Fin n → T) (pad : P → Fin m → T)
    (s : (D × (K × P)) × Layout n m) : DataTape n m T :=
  ((db s.1.1, keyedTable stash pad s.1.2), s.2)

def dealerKeys (stash : K → Fin n → T) (pad : P → Fin m → T)
    (s : (D × Layout n m) × (K × P)) : DealerTape n m T D :=
  (s.1, keyedTable stash pad s.2)

private theorem count_le_bad {A : Type} (xs : List A) (p q bad : A → Bool)
    (agree : ∀ x, bad x = false → p x = q x) :
    xs.countP p ≤ xs.countP q + xs.countP bad := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons]
    cases hb : bad x with
    | false => rw [agree x hb]; cases q x <;> simp <;> omega
    | true => cases p x <;> cases q x <;> simp <;> omega

private theorem sum_error (xs : List R) (f g : R → Nat) (e : Nat)
    (h : ∀ r, f r ≤ g r + e) :
    (xs.map f).sum ≤ (xs.map g).sum + xs.length * e := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

private theorem normalized (a b e d : Nat) (nz : 0 < d)
    (h : a ≤ b + e) (h' : b ≤ a + e) :
    ((a : Rat)/d - b/d).abs ≤ (e : Rat)/d := by
  have ha : (a : Rat) ≤ (b : Rat) + (e : Rat) := by exact_mod_cast h
  have hb : (b : Rat) ≤ (a : Rat) + (e : Rat) := by exact_mod_cast h'
  have pos : (0 : Rat) < d := by exact_mod_cast nz
  have inv := Rat.le_of_lt (Rat.inv_pos.mpr pos)
  have forward := Rat.mul_le_mul_of_nonneg_right ha inv
  have backward := Rat.mul_le_mul_of_nonneg_right hb inv
  unfold Rat.abs
  split <;> grind

def badProbability (g : NonemptyEnumeration A) (bad : A → Bool) : Rat :=
  (g.tapes.countP bad : Rat) / g.tapes.length

private theorem approximate_coupling (g : NonemptyEnumeration A) (coins : NonemptyEnumeration R)
    (real sim : A → V) (e : Iso A A) (bad : A → Bool)
    (agree : ∀ x, bad x = false → real x = sim (e.toFun x)) (test : R → V → Bool) :
    (acceptProbability g coins real test - acceptProbability g coins sim test).abs ≤
      badProbability g bad := by
  have oneSide (u v : A → V) (same : ∀ x, bad x = false → u x = v x) :=
    sum_error coins.tapes (fun r => g.tapes.countP (fun x => test r (u x)))
      (fun r => g.tapes.countP (fun x => test r (v x))) (g.tapes.countP bad)
      (fun r => count_le_bad _ _ _ _ fun x hx => congrArg (test r) (same x hx))
  have left := oneSide real (sim ∘ e.toFun) agree
  have right := oneSide (sim ∘ e.toFun) real (fun x hx => (agree x hx).symm)
  have coupling : UniformEquivalent (sim ∘ e.toFun) sim := by
    exact ⟨e, fun x => (rfl : sim (e.toFun x) = sim (e.toFun x))⟩
  have eq (r : R) := coupling.eventCount_eq g.tapes g.tapes g.nodup g.nodup
    g.complete g.complete (test r)
  simp only [eq] at left right
  have bound := normalized _ _ _ _ (Nat.mul_pos g.positive coins.positive) left right
  have obs : (0 : Rat) < coins.tapes.length := by exact_mod_cast coins.positive
  unfold acceptProbability badProbability
  refine Rat.le_trans bound ?_
  simp only [Rat.natCast_mul, Rat.div_def, Rat.inv_mul_rev]
  let c : Rat := coins.tapes.length
  let b : Rat := g.tapes.countP bad
  let s : Rat := g.tapes.length
  calc
    c * b * (c⁻¹ * s⁻¹) = (c * c⁻¹) * (b * s⁻¹) := by grind only
    _ ≤ b * s⁻¹ := by rw [Rat.mul_inv_cancel c (Rat.ne_of_gt obs), Rat.one_mul]; exact Rat.le_refl

/-- Advantage of the explicit table-oracle test. `keys` includes independent
    setup coins and `random` enumerates all random tables and the shuffle.
    In the dealer case the challenge retains its genuine, disclosed DB key. -/
def tableAdvantage (keys : NonemptyEnumeration K) (random : NonemptyEnumeration A)
    (coins : NonemptyEnumeration R) (expand : K → A) (test : R → A → Bool) : Rat :=
  (acceptProbability keys coins expand test - acceptProbability random coins id test).abs

private theorem reduce (keys : NonemptyEnumeration K) (random : NonemptyEnumeration A)
    (coins : NonemptyEnumeration R) (expand : K → A) (real sim : A → V) (e : Iso A A)
    (bad : A → Bool) (agree : ∀ x, bad x = false → real x = sim (e.toFun x))
    (test : R → V → Bool) :
    (acceptProbability keys coins (real ∘ expand) test - acceptProbability random coins sim test).abs ≤
    tableAdvantage keys random coins expand (fun r x => test r (real x)) + badProbability random bad := by
  have h := approximate_coupling random coins real sim e bad agree test
  let p := acceptProbability keys coins (real ∘ expand) test
  let r := acceptProbability random coins real test
  let s := acceptProbability random coins sim test
  change (r - s).abs ≤ _ at h
  change (p - s).abs ≤ (p - r).abs + _
  have tri : (p-s).abs ≤ (p-r).abs + (r-s).abs := by
    unfold Rat.abs
    split <;> split <;> split <;> grind
  grind

theorem data_advantage_bound [DecidableEq T] (db : D → Table n m T)
    (stash : K → Fin n → T) (pad : P → Fin m → T) (q : Trace n m)
    (keys : NonemptyEnumeration ((D × (K × P)) × Layout n m))
    (random : NonemptyEnumeration (DataTape n m T)) (coins : NonemptyEnumeration R)
    (test : R → DataView n m T → Bool) :
    (acceptProbability keys coins (dataReal q ∘ dataKeys db stash pad) test -
       acceptProbability random coins dataSim test).abs ≤
    tableAdvantage keys random coins (dataKeys db stash pad) (fun r x => test r (dataReal q x)) +
      badProbability random (fun x => collides x.1.2) :=
  reduce keys random coins _ _ _ (dataChange q) _
    (fun x h => (data_agrees q x (injective_of_no_collision _ h)).symm) test

theorem dealer_advantage_bound [DecidableEq T] (db : D → Table n m T)
    (stash : K → Fin n → T) (pad : P → Fin m → T) (q : Trace n m)
    (keys : NonemptyEnumeration ((D × Layout n m) × (K × P)))
    (random : NonemptyEnumeration (DealerTape n m T D)) (coins : NonemptyEnumeration R)
    (test : R → DealerView n m T D → Bool) :
    (acceptProbability keys coins (dealerReal db q ∘ dealerKeys stash pad) test -
       acceptProbability random coins (dealerSim db) test).abs ≤
    tableAdvantage keys random coins (dealerKeys stash pad) (fun r x => test r (dealerReal db q x)) +
      badProbability random (fun x => collides x.2) :=
  reduce keys random coins _ _ _ (dealerChange q) _
    (fun x h => (dealer_agrees db q x (injective_of_no_collision _ h)).symm) test

private theorem addresses_nodup (n m : Nat) : (addresses n m).Nodup := by
  apply List.nodup_append.mpr
  exact ⟨(List.nodup_finRange n).map _ fun _ _ h e => h (Sum.inl.inj e),
    (List.nodup_finRange m).map _ fun _ _ h e => h (Sum.inr.inj e), by
      intro a ha b hb eq
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
      contradiction⟩

private theorem table_words (t : NonemptyEnumeration (Table n m T)) (tags : NonemptyEnumeration T) :
    (t.tapes.map (fun f => (addresses n m).map f)).Perm (Collisions.tables tags.tapes (n+m)) := by
  let addrs := addresses n m
  have len : addrs.length = n+m := by simp [addrs, addresses]
  have injective : Function.Injective (fun f : Table n m T => addrs.map f) :=
    fun _ _ heq => funext fun x => List.map_inj_left.mp heq x (mem_addresses x)
  apply (List.perm_ext_iff_of_nodup (t.nodup.map _ fun _ _ h e => h (injective e))
    (Collisions.tables_nodup _ tags.nodup _)).mpr
  intro xs
  constructor
  · intro hyp
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hyp
    have h := Collisions.tables_complete tags.tapes (addrs.map f) (fun x _ => tags.complete x)
    simpa only [List.length_map, len] using h
  · intro hx
    have lengthTable {d : Nat} {row : List T} (hr : row ∈ Collisions.tables tags.tapes d) :
        row.length = d := by
      induction d generalizing row with
      | zero => simp [Collisions.tables] at hr; simp [hr]
      | succ d ih =>
        obtain ⟨tail, htail, hhead⟩ := List.mem_flatMap.mp hr
        obtain ⟨head, _, rfl⟩ := List.mem_map.mp hhead
        simp [ih htail]
    have hxlen : xs.length = addrs.length := (lengthTable hx).trans len.symm
    letI : BEq (Addr n m) := ⟨fun a b => decide (a = b)⟩
    letI : LawfulBEq (Addr n m) := {eq_of_beq := of_decide_eq_true, rfl := of_decide_eq_self_eq_true _}
    let f : Table n m T := fun a =>
      xs[addrs.idxOf a]'(hxlen ▸ List.idxOf_lt_length_of_mem (mem_addresses a))
    refine List.mem_map.mpr ⟨f, t.complete _, ?_⟩
    apply List.ext_getElem (by simpa only [List.length_map] using hxlen.symm)
    intro i hi _
    simp only [List.getElem_map, f]
    congr 1
    exact (addresses_nodup n m).idxOf_getElem i (by simpa using hi)

private def productList (xs : List X) (ys : List Y) := xs.flatMap fun x => ys.map (x, ·)

private theorem product_nodup {xs : List X} {ys : List Y} (hx : xs.Nodup) (hy : ys.Nodup) :
    (productList xs ys).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x _
    exact hy.map _ fun _ _ h e => h (congrArg Prod.snd e)
  · apply List.Pairwise.imp _ hx
    intro x y hne a ha b hb
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
    exact fun h => hne (congrArg Prod.fst h)

/-- An actual product-tape collision rate equals the rate on the uniform label
    table. Other independent coins may include the database key or table and
    the shuffle. -/
theorem collision_bound [DecidableEq T] (random : NonemptyEnumeration A)
    (split : Iso A (X × Table n m T)) (other : NonemptyEnumeration X)
    (tags : NonemptyEnumeration T) :
    badProbability random (fun a => collides (split.toFun a).2) ≤
      ((n+m) * (n+m-1) : Nat) / ((2 * tags.tapes.length : Nat) : Rat) := by
  let tab := allTables n m tags
  have words := table_words tab tags
  have wordLength := words.length_eq
  simp only [List.length_map] at wordLength
  have wordCount := words.countP_eq (fun xs => decide (¬xs.Nodup))
  change _ = Collisions.badCount tags.tapes (n+m) at wordCount
  simp only [List.countP_map, Function.comp_def] at wordCount
  have prodPerm : (random.tapes.map split.toFun).Perm (productList other.tapes tab.tapes) := by
    apply (List.perm_ext_iff_of_nodup (random.nodup.map _ fun a b hab h =>
      hab (by simpa only [split.left_inv] using congrArg split.invFun h))
      (product_nodup other.nodup tab.nodup)).mpr
    intro x
    exact ⟨fun _ => List.mem_flatMap.mpr ⟨x.1, other.complete _, List.mem_map.mpr
      ⟨x.2, tab.complete _, rfl⟩⟩, fun _ =>
      List.mem_map.mpr ⟨split.invFun x, random.complete _, split.right_inv x⟩⟩
  have denom := prodPerm.length_eq
  simp only [List.length_map, productList, List.length_flatMap, List.map_const',
    List.sum_replicate_nat] at denom
  have num := prodPerm.countP_eq (fun x => collides x.2)
  simp only [productList, List.countP_map, List.countP_flatMap, Function.comp_def,
    List.map_const', List.sum_replicate_nat] at num
  have birthday := Collisions.birthday_bound tags.tapes tags.nodup (n+m)
  change tab.tapes.countP collides = _ at wordCount
  rw [← wordCount, ← wordLength] at birthday
  have hscaled := Nat.mul_le_mul_left other.tapes.length birthday
  have bound : random.tapes.countP (fun a => collides (split.toFun a).2) * (2 * tags.tapes.length) ≤
      ((n+m) * (n+m-1)) * random.tapes.length := by
    rw [num, denom]
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hscaled
  have cross : (random.tapes.countP (fun a => collides (split.toFun a).2) : Rat) *
      (2 * tags.tapes.length : Nat) ≤ (((n+m) * (n+m-1) : Nat) : Rat) * random.tapes.length := by
    exact_mod_cast bound
  have rpos : (0 : Rat) < random.tapes.length := by exact_mod_cast random.positive
  have qpos : (0 : Rat) < (2 * tags.tapes.length : Nat) := by
    exact_mod_cast Nat.mul_pos (by decide : 0 < 2) tags.positive
  have ratio (a b c d : Rat) (hb : 0 < b) (hd : 0 < d) (h : a*d ≤ c*b) :
      a/b ≤ c/d := by
    apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos hb hd)
    calc
      (a/b) * (b*d) = a*d := by rw [← Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt hb)]
      _ ≤ c*b := h
      _ = (c/d) * (b*d) := by rw [Rat.mul_comm b d, ← Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt hd)]
  exact ratio _ _ _ _ rpos qpos cross

/-- Separate the component being counted from independent setup coordinates. -/
def dataStashSplit : Iso (DataTape n m T) ((Table n m T × Layout n m) × Table n m T) :=
  ⟨fun ((db, stash), p) => ((db, p), stash), fun ((db, p), stash) => ((db, stash), p),
   fun _ => rfl, fun _ => rfl⟩

def dataDbSplit : Iso (DataTape n m T) ((Table n m T × Layout n m) × Table n m T) :=
  ⟨fun ((db, stash), p) => ((stash, p), db), fun ((stash, p), db) => ((db, stash), p),
   fun _ => rfl, fun _ => rfl⟩

private noncomputable def otherEnumeration (random : NonemptyEnumeration A) (split : Iso A (X × Y)) :
    NonemptyEnumeration X := by
  let pair := split.toFun (random.tapes[0]'random.positive)
  let cover : TapeCover A := ⟨random.tapes, random.complete⟩
  let projected := cover.mapOnto (fun a => (split.toFun a).1) fun x =>
    ⟨split.invFun (x, pair.2), congrArg Prod.fst (split.right_inv (x, pair.2))⟩
  exact projected.enumeration pair.1

def birthdayRate (coordinates alphabetSize : Nat) : Rat :=
  ((coordinates * (coordinates-1) : Nat) : Rat) / ((2 * alphabetSize : Nat) : Rat)

theorem data_stash_collision [DecidableEq T] (random : NonemptyEnumeration (DataTape n m T))
    (tags : NonemptyEnumeration T) :
    badProbability random (fun a => collides a.1.2) ≤ birthdayRate (n+m) tags.tapes.length :=
  collision_bound random dataStashSplit (otherEnumeration random dataStashSplit) tags

theorem data_db_collision [DecidableEq T] (random : NonemptyEnumeration (DataTape n m T))
    (tags : NonemptyEnumeration T) :
    badProbability random (fun a => collides a.1.1) ≤ birthdayRate (n+m) tags.tapes.length :=
  collision_bound random dataDbSplit (otherEnumeration random dataDbSplit) tags

theorem dealer_stash_collision [DecidableEq T] (random : NonemptyEnumeration (DealerTape n m T D))
    (tags : NonemptyEnumeration T) :
    badProbability random (fun a => collides a.2) ≤ birthdayRate (n+m) tags.tapes.length :=
  collision_bound random (Iso.refl _) (otherEnumeration random (Iso.refl _)) tags

end Shark.TagSetup
