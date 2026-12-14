import Shark.Circuits
import Lean

/-! Deriving circuits for the model's own functions.

    Sizes are tracked as syntactic polynomials in a few variables (the unit
    gate cost and the model's dimensions), so that one size expression serves
    every parameter choice. The `comp` tactic builds a circuit by following
    the structure of a term: constants are free, pairs and bundles are wired,
    registered gates are charged, and unknown model definitions are unfolded.

    Evaluation is lazy and shares work. A value that depends on the input is
    named once and becomes a wire. A name is kept only if the evaluated result
    still refers to it. A case analysis on a value that does not depend on the
    input is done outside the circuit, one circuit per case, under a common
    size. The tactic only searches: the kernel checks the proof term it
    returns, so its code is not part of what has to be trusted. -/
namespace Shark.Circuits

inductive Poly where
  | const (k : Nat)
  | var (i : Nat)
  | add (a b : Poly)
  | mul (a b : Poly)

def Poly.eval (v : Nat → Nat) : Poly → Nat
  | .const k => k
  | .var i => v i
  | .add a b => a.eval v + b.eval v
  | .mul a b => a.eval v * b.eval v

theorem Polynomial.const (k : Nat) : Polynomial (fun _ => k) :=
  ⟨k, 0, fun _ => by simp⟩

theorem Polynomial.mul {s t : Nat → Nat} (hs : Polynomial s) (ht : Polynomial t) :
    Polynomial (fun l => s l * t l) := by
  obtain ⟨a, z, ha⟩ := hs
  obtain ⟨b, y, hb⟩ := ht
  refine ⟨a * b, z + y, fun l => ?_⟩
  calc s l * t l ≤ (a * (l+1)^z) * (b * (l+1)^y) := Nat.mul_le_mul (ha l) (hb l)
    _ = a * b * (l+1)^(z+y) := by rw [Nat.pow_add]; ac_rfl

/-- A size polynomial is polynomial in the security parameter when each of
    its variables is. -/
theorem Poly.polynomial (R : Poly) (v : Nat → Nat → Nat)
    (hv : ∀ i, Polynomial (fun l => v l i)) : Polynomial (fun l => R.eval (v l)) := by
  induction R with
  | const k => exact Polynomial.const k
  | var i => exact hv i
  | add a b iha ihb => exact iha.add ihb
  | mul a b iha ihb => exact iha.mul ihb

/-- A gate of the basis computing `f` at cost at most `c`. -/
def Basis.Has (base : Basis) {A B : Type} [Shape A] [Shape B] (f : A → B) (c : Nat) : Prop :=
  ∃ g : base.Gate A B, base.eval g = f ∧ base.cost g ≤ c

/-- `f` has a circuit whose size is the polynomial `R` at the assignment `v`. -/
def PComp (base : Basis) (v : Nat → Nat) (R : Poly) {A B : Type} [Shape A] [Shape B] (f : A → B) : Prop :=
  Computable base (R.eval v) f

/-- Marks a bundle that a circuit computes once and then reads, instead of
    recomputing it at each use. -/
def wire {α : Type} (a : α) : α := a

/-- A fixed list is no longer than the size polynomial `P`. Found by instance
    search, so a loop rule applies only where a bound is known. -/
class LenLe (v : Nat → Nat) {α : Type} (L : List α) (P : outParam Poly) : Prop where
  le : L.length ≤ P.eval v

instance {v : Nat → Nat} {α β : Type} {L : List α} {P : Poly} [h : LenLe v L P] (f : α → β) :
    LenLe v (L.map f) P := ⟨by simpa using h.le⟩

instance {v : Nat → Nat} {α : Type} {L : List α} {P : Poly} [h : LenLe v L P] :
    LenLe v L.reverse P := ⟨by simpa using h.le⟩

instance {v : Nat → Nat} {α β : Type} {L : List α} {M : List β} {P : Poly} [h : LenLe v L P] :
    LenLe v (L.zip M) P :=
  ⟨Nat.le_trans (by simp only [List.length_zip]; exact Nat.min_le_left _ _) h.le⟩

private theorem sum_le (xs : List X) (g : X → Nat) (s : Nat) (h : ∀ x, g x ≤ s) :
    (xs.map g).sum ≤ xs.length * s := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := h x
    omega

namespace PComp
variable {base : Basis} {v : Nat → Nat}
variable {A B C D E F Y : Type} [Shape A] [Shape B] [Shape C] [Shape D] [Shape E] [Shape F] [Shape Y]

theorem const (b : B) : PComp base v (.const 0) (fun _ : A => b) :=
  Computable.const base b

theorem ident : PComp base v (.const 0) (fun a : A => a) :=
  ⟨.id, rfl, Nat.le_refl _⟩

theorem pair {a : Y → A} {b : Y → B} (ha : PComp base v R a) (hb : PComp base v Q b) :
    PComp base v (R.add Q) (fun y => (a y, b y)) := by
  obtain ⟨F, ef, bf⟩ := ha
  obtain ⟨G, eg, bg⟩ := hb
  exact ⟨.pair F G, by funext y; simp only [Circuit.eval, ef, eg], Nat.add_le_add bf bg⟩

theorem fst {a : Y → A × B} (ha : PComp base v R a) : PComp base v R (fun y => (a y).1) := by
  obtain ⟨F, ef, bf⟩ := ha
  exact ⟨.comp F .fst, by funext y; simp only [Circuit.eval, ef], by simpa [Circuit.size] using bf⟩

theorem snd {a : Y → A × B} (ha : PComp base v R a) : PComp base v R (fun y => (a y).2) := by
  obtain ⟨F, ef, bf⟩ := ha
  exact ⟨.comp F .snd, by funext y; simp only [Circuit.eval, ef], by simpa [Circuit.size] using bf⟩

/-- Read a bundle at a fixed position. -/
theorem app {I : Type} {a : Y → I → B} (i : I) (ha : PComp base v R a) :
    PComp base v R (fun y => a y i) := by
  obtain ⟨F, ef, bf⟩ := ha
  exact ⟨.comp F (.app i), by funext y; simp only [Circuit.eval, ef], by simpa [Circuit.size] using bf⟩

theorem then_ {a : Y → A} {g : A → B} (ha : PComp base v R a) (hg : PComp base v Q g) :
    PComp base v (R.add Q) (fun y => g (a y)) := Computable.comp ha hg

theorem le {f : A → B} {Q : Poly} (h : PComp base v R f) (hle : R.eval v ≤ Q.eval v) :
    PComp base v Q f := Computable.mono h hle

theorem weaken {f : A → B} (Q : Poly) (h : PComp base v R f) : PComp base v (R.add Q) f :=
  Computable.mono h (Nat.le_add_right _ _)

theorem weaken' {f : A → B} (R : Poly) (h : PComp base v Q f) : PComp base v (R.add Q) f :=
  Computable.mono h (Nat.le_add_left _ _)

/-- A bundle over `Fin n` costs `n` times a uniform bound on its entries. -/
theorem pi {f : Y → Fin n → B} (j : Nat) (hn : n ≤ v j)
    (h : ∀ i, PComp base v R (fun y => f y i)) : PComp base v ((Poly.var j).mul R) f := by
  refine ⟨.pi fun i => Classical.choose (h i), ?_, ?_⟩
  · funext y i
    exact congrFun (Classical.choose_spec (h i)).1 y
  · have each (i : Fin n) := (Classical.choose_spec (h i)).2
    have total := sum_le (List.finRange n) (fun i => (Classical.choose (h i)).size) (R.eval v) each
    simp only [List.length_finRange] at total
    exact Nat.le_trans total (Nat.mul_le_mul_right _ hn)

/-- A branch on a condition that does not depend on the input. -/
theorem dite {c : Prop} [Decidable c] {a : c → Y → B} {b : ¬c → Y → B}
    (ha : ∀ h, PComp base v R (a h)) (hb : ∀ h, PComp base v Q (b h)) :
    PComp base v (R.add Q) (fun y => if h : c then a h y else b h y) := by
  by_cases h : c
  · simp only [h, ↓reduceDIte]; exact (ha h).weaken Q
  · simp only [h, ↓reduceDIte]; exact (hb h).weaken' R

theorem ite {c : Prop} [Decidable c] {a b : Y → B}
    (ha : PComp base v R a) (hb : PComp base v Q b) :
    PComp base v (R.add Q) (fun y => if c then a y else b y) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ha.weaken Q
  · simp only [h, ↓reduceIte]; exact hb.weaken' R

/-- A gate charged at the unit cost `v 0`. -/
theorem gate {g : A → B} {a : Y → A} (h : base.Has g (v 0)) (ha : PComp base v R a) :
    PComp base v (R.add (.var 0)) (fun y => g (a y)) := by
  obtain ⟨F, ef, bf⟩ := ha
  obtain ⟨G, eg, bg⟩ := h
  exact ⟨.comp F (.gate G), by funext y; simp only [Circuit.eval, ef, eg],
    by simp only [Circuit.size, Poly.eval]; exact Nat.add_le_add bf bg⟩

/-! Gates on several inputs take them as a tuple. -/

theorem gate3 {g : A → B → C → D} {a : Y → A} {b : Y → B} {c : Y → C}
    (h : base.Has (fun x : A × B × C => g x.1 x.2.1 x.2.2) (v 0))
    (ha : PComp base v Ra a) (hb : PComp base v Rb b) (hc : PComp base v Rc c) :
    PComp base v ((Ra.add (Rb.add Rc)).add (.var 0)) (fun y => g (a y) (b y) (c y)) :=
  gate h (ha.pair (hb.pair hc))

theorem gate2 {g : A → B → C} {a : Y → A} {b : Y → B}
    (h : base.Has (fun x : A × B => g x.1 x.2) (v 0))
    (ha : PComp base v Ra a) (hb : PComp base v Rb b) :
    PComp base v ((Ra.add Rb).add (.var 0)) (fun y => g (a y) (b y)) :=
  gate h (ha.pair hb)

theorem gate4 {g : A → B → C → D → E} {a : Y → A} {b : Y → B} {c : Y → C} {d : Y → D}
    (h : base.Has (fun x : A × B × C × D => g x.1 x.2.1 x.2.2.1 x.2.2.2) (v 0))
    (ha : PComp base v Ra a) (hb : PComp base v Rb b) (hc : PComp base v Rc c)
    (hd : PComp base v Rd d) :
    PComp base v ((Ra.add (Rb.add (Rc.add Rd))).add (.var 0)) (fun y => g (a y) (b y) (c y) (d y)) :=
  gate h (ha.pair (hb.pair (hc.pair hd)))

theorem gate5 {g : A → B → C → D → E → F} {a : Y → A} {b : Y → B} {c : Y → C} {d : Y → D}
    {e : Y → E}
    (h : base.Has (fun x : A × B × C × D × E => g x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) (v 0))
    (ha : PComp base v Ra a) (hb : PComp base v Rb b) (hc : PComp base v Rc c)
    (hd : PComp base v Rd d) (he : PComp base v Re e) :
    PComp base v ((Ra.add (Rb.add (Rc.add (Rd.add Re)))).add (.var 0)) (fun y => g (a y) (b y) (c y) (d y) (e y)) :=
  gate h (ha.pair (hb.pair (hc.pair (hd.pair he))))

section
variable {A1 A2 A3 A4 A5 A6 A7 A8 A9 Z : Type}
variable [Shape A1] [Shape A2] [Shape A3] [Shape A4] [Shape A5] [Shape A6] [Shape A7]
variable [Shape A8] [Shape A9] [Shape Z]

theorem gate7 {g : A1 → A2 → A3 → A4 → A5 → A6 → A7 → Z}
    {a1 : Y → A1} {a2 : Y → A2} {a3 : Y → A3} {a4 : Y → A4} {a5 : Y → A5} {a6 : Y → A6}
    {a7 : Y → A7}
    (h : base.Has (fun x : A1 × A2 × A3 × A4 × A5 × A6 × A7 =>
      g x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2) (v 0))
    (h1 : PComp base v R1 a1) (h2 : PComp base v R2 a2) (h3 : PComp base v R3 a3)
    (h4 : PComp base v R4 a4) (h5 : PComp base v R5 a5) (h6 : PComp base v R6 a6)
    (h7 : PComp base v R7 a7) :
    PComp base v ((R1.add (R2.add (R3.add (R4.add (R5.add (R6.add R7)))))).add (.var 0))
      (fun y => g (a1 y) (a2 y) (a3 y) (a4 y) (a5 y) (a6 y) (a7 y)) :=
  gate h (h1.pair (h2.pair (h3.pair (h4.pair (h5.pair (h6.pair h7))))))

theorem gate8 {g : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → Z}
    {a1 : Y → A1} {a2 : Y → A2} {a3 : Y → A3} {a4 : Y → A4} {a5 : Y → A5} {a6 : Y → A6}
    {a7 : Y → A7} {a8 : Y → A8}
    (h : base.Has (fun x : A1 × A2 × A3 × A4 × A5 × A6 × A7 × A8 =>
      g x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2) (v 0))
    (h1 : PComp base v R1 a1) (h2 : PComp base v R2 a2) (h3 : PComp base v R3 a3)
    (h4 : PComp base v R4 a4) (h5 : PComp base v R5 a5) (h6 : PComp base v R6 a6)
    (h7 : PComp base v R7 a7) (h8 : PComp base v R8 a8) :
    PComp base v ((R1.add (R2.add (R3.add (R4.add (R5.add (R6.add (R7.add R8))))))).add (.var 0))
      (fun y => g (a1 y) (a2 y) (a3 y) (a4 y) (a5 y) (a6 y) (a7 y) (a8 y)) :=
  gate h (h1.pair (h2.pair (h3.pair (h4.pair (h5.pair (h6.pair (h7.pair h8)))))))

theorem gate9 {g : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → Z}
    {a1 : Y → A1} {a2 : Y → A2} {a3 : Y → A3} {a4 : Y → A4} {a5 : Y → A5} {a6 : Y → A6}
    {a7 : Y → A7} {a8 : Y → A8} {a9 : Y → A9}
    (h : base.Has (fun x : A1 × A2 × A3 × A4 × A5 × A6 × A7 × A8 × A9 =>
      g x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1
        x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2) (v 0))
    (h1 : PComp base v R1 a1) (h2 : PComp base v R2 a2) (h3 : PComp base v R3 a3)
    (h4 : PComp base v R4 a4) (h5 : PComp base v R5 a5) (h6 : PComp base v R6 a6)
    (h7 : PComp base v R7 a7) (h8 : PComp base v R8 a8) (h9 : PComp base v R9 a9) :
    PComp base v ((R1.add (R2.add (R3.add (R4.add (R5.add (R6.add (R7.add (R8.add R9)))))))).add (.var 0))
      (fun y => g (a1 y) (a2 y) (a3 y) (a4 y) (a5 y) (a6 y) (a7 y) (a8 y) (a9 y)) :=
  gate h (h1.pair (h2.pair (h3.pair (h4.pair (h5.pair (h6.pair (h7.pair (h8.pair h9))))))))

end

/-! Case analysis on a value that does not depend on the input. One size
    covers all cases. -/

theorem boolCases {f : Bool → Y → B} (h1 : PComp base v R (f true)) (h2 : PComp base v Q (f false))
    (x : Bool) : PComp base v (R.add Q) (f x) := by
  cases x
  · exact h2.weaken' R
  · exact h1.weaken Q

theorem optionCases {f : Option X → Y → B} (h1 : PComp base v R (f none))
    (h2 : ∀ a, PComp base v Q (f (some a))) (x : Option X) : PComp base v (R.add Q) (f x) := by
  cases x with
  | none => exact h1.weaken Q
  | some a => exact (h2 a).weaken' R

theorem sumCases {f : X ⊕ Z → Y → B} (h1 : ∀ a, PComp base v R (f (.inl a)))
    (h2 : ∀ a, PComp base v Q (f (.inr a))) (x : X ⊕ Z) : PComp base v (R.add Q) (f x) := by
  cases x with
  | inl a => exact (h1 a).weaken Q
  | inr a => exact (h2 a).weaken' R

end PComp

/-! ### The tactic -/

open Lean Meta Elab Tactic

/-- Model functions that have their own circuit rule and must not be opened. -/
initialize compOpaqueExt : SimplePersistentEnvExtension Name NameSet ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun s n => s.insert n
    addImportedFn := fun ass => ass.foldl (fun s a => a.foldl (fun s n => s.insert n) s) {}
  }

/-- `comp_opaque f g …` declares that `comp` uses rules for these functions. -/
elab "comp_opaque " ids:ident+ : command => do
  for id in ids do
    let n ← Lean.Elab.Command.liftCoreM (realizeGlobalConstNoOverload id)
    modifyEnv (compOpaqueExt.addEntry · n)

/-- Definitions the fallback may open: the model's own, and a few helpers. -/
private def opensHead (c : Name) : Bool :=
  let u := (privateToUserName? c).getD c
  u.getRoot == `Shark || c == ``Id.run || c == ``id || c == ``Function.comp ||
    c == ``Option.getD || c == ``Option.map || c == ``Option.elim || c == ``Option.isSome ||
    c == ``Option.bind || c == ``Sum.elim

/-- Functions that inspect the shape of one argument: its position. They
    are opened only once that argument is a built value. -/
private def evalFirst (c : Name) : Option Nat :=
  if c == ``Option.elim then some 2
  else if c == ``Option.getD then some 1
  else if c == ``Option.map then some 3
  else if c == ``Option.isSome then some 1
  else if c == ``Option.bind then some 2
  else if c == ``Sum.elim then some 5
  else none

private def monadHead (c : Name) : Bool :=
  c == ``Pure.pure || c == ``Bind.bind || c == ``Functor.map

/-- A term that is the input itself, or a field or entry read from it. -/
private partial def isAtomic (e : Expr) : Bool :=
  match e with
  | .fvar _ => true
  | .proj _ _ s => isAtomic s
  | .app f a =>
    if e.isAppOfArity ``Prod.fst 3 || e.isAppOfArity ``Prod.snd 3 then isAtomic a else isAtomic f
  | _ => false

/-- Values that are named and computed once. Lists and functions are kept
    symbolic, so that loops over them and reads from them stay visible. -/
private partial def bindable (ty : Expr) : MetaM Bool := do
  let ty ← whnf ty
  match ty with
  | .forallE .. => pure false
  | .sort _ => pure false
  | _ => pure (!ty.isAppOf ``List)

/-- Open the definition at the head, first naming each argument that depends
    on the input so that it is computed once. -/
private def openHead (dep : Expr → Bool) (e : Expr) : MetaM (Option Expr) := do
  let fn := e.getAppFn
  let args := e.getAppArgs
  let rec go (k : Nat) (acc lets : Array Expr) : MetaM (Option Expr) := do
    if h : k < args.size then
      let a := args[k]
      if dep a && !isAtomic a && !a.isLambda && (← bindable (← inferType a)) then
        withLetDecl `a (← inferType a) a fun x => go (k+1) (acc.push x) (lets.push x)
      else go (k+1) (acc.push a) lets
    else
      match ← unfoldDefinition? (mkAppN fn acc) with
      | some e' => return some (← mkLetFVars lets e')
      | none => return none
  go 0 #[] #[]

/-- One head step of symbolic evaluation. Local definitions are never inlined
    here: a `let` that reaches the head is returned for the caller to share. -/
partial def stepExpr (dep : Expr → Bool) (e : Expr) : MetaM (Option Expr) := do
  if e.isLet then return none
  let float (rebuild : Expr → Expr) (s : Expr) : Expr :=
    match s with
    | .letE z t a b nd => .letE z t a (rebuild b) nd
    | _ => rebuild s
  -- A local definition already sitting where a value is inspected moves outward.
  let stepArg (a : Expr) : MetaM (Option Expr) := do
    let a := a.consumeMData
    if a.isLet then return some a else stepExpr dep a
  if let .letE z t a b nd := e.getAppFn.consumeMData then
    if e.isApp then return some (.letE z t a (mkAppN b e.getAppArgs) nd)
  -- A scrutinee is evaluated before the match that consumes it.
  if let .const c _ := e.getAppFn then
    if let some minfo ← getMatcherInfo? c then
      let args := e.getAppArgs
      for k in [minfo.numParams + 1 : minfo.numParams + 1 + minfo.numDiscrs] do
        if h : k < args.size then
          if let some d' ← stepArg args[k] then
            return some (float (fun b => mkAppN e.getAppFn (args.set! k b)) d')
  let e1 ← withConfig (fun c => { c with zeta := false }) (whnfCore e)
  if e1 != e then return some e1
  match e with
  | .proj n i s =>
    match ← stepArg s with
    | some s' => return some (float (fun b => .proj n i b) s')
    | none => return none
  | _ =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    let .const c _ := fn | return none
    if (compOpaqueExt.getState (← getEnv)).contains c then return none
    if let some info ← getProjectionFnInfo? c then
      if h : info.numParams < args.size then
        if let some s' ← stepArg args[info.numParams] then
          return some (float (fun b => mkAppN fn (args.set! info.numParams b)) s')
        -- Reading a field of a record that is already built reduces.
        if let .const sc _ := args[info.numParams].getAppFn then
          if let .ctorInfo _ ← getConstInfo sc then
            if let some e2 ← unfoldDefinition? e then return some e2
        -- A field of anything else stays as it is: it may be a gate.
        if !monadHead c then return none
    if let some minfo ← getMatcherInfo? c then
      for k in [minfo.numParams + 1 : minfo.numParams + 1 + minfo.numDiscrs] do
        if h : k < args.size then
          if let some d' ← stepArg args[k] then
            return some (float (fun b => mkAppN fn (args.set! k b)) d')
      return none
    if monadHead c then
      let e2 ← whnf e
      if e2 != e then return some e2
    if let some k := evalFirst c then
      if h : k < args.size then
        if let some a' ← stepArg args[k] then
          return some (float (fun b => mkAppN fn (args.set! k b)) a')
        let a := args[k]
        if dep a then
          let env ← getEnv
          let built : Bool := match a.getAppFn with
            | .const d _ => (match env.find? d with | some (.ctorInfo _) => true | _ => false)
            | _ => false
          if !built then return none
    if opensHead c then return ← openHead dep e
    return none

/-- Reduce field reads of records that are already built. -/
private def projSimp (e : Expr) : MetaM Expr :=
  Core.transform e (post := fun e => do
    let env ← getEnv
    let built (s : Expr) : Option (ConstructorVal × Array Expr) :=
      match s.getAppFn with
      | .const c _ =>
        match env.find? c with
        | some (.ctorInfo ci) =>
          if s.getAppNumArgs == ci.numParams + ci.numFields && !isClass env ci.induct then
            some (ci, s.getAppArgs) else none
        | _ => none
      | _ => none
    match e with
    | .proj _ i s =>
      match built s.consumeMData with
      | some (ci, as) => return .done as[ci.numParams + i]!
      | none => return .done e
    | .app .. =>
      let .const c _ := e.getAppFn | return .done e
      let some info := env.getProjectionFnInfo? c | return .done e
      let args := e.getAppArgs
      if h : info.numParams < args.size then
        match built args[info.numParams].consumeMData with
        | some (ci, as) =>
          let field := as[ci.numParams + info.i]!
          return .done (mkAppN field (args.extract (info.numParams + 1) args.size)).headBeta
        | none => return .done e
      else return .done e
    | _ => return .done e)

/-- Lazy evaluation state: input-dependent values that are named but whose
    circuits are built only if the result turns out to need them. -/
private structure LazyState where
  lctx : LocalContext
  vals : Array (FVarId × Expr) := #[]
  cur : Expr

private abbrev LazyM := StateRefT LazyState MetaM

private def inCtx (x : MetaM α) : LazyM α := do
  let s ← get
  withLCtx s.lctx (← getLocalInstances) x

private def depFn (y : FVarId) : LazyM (Expr → Bool) := do
  let s ← get
  pure fun e => e.hasAnyFVar fun f => f == y || s.vals.any (·.1 == f)

private def newVar (n : Name) (ty val : Expr) : LazyM Expr := do
  let fv ← mkFreshFVarId
  modify fun s => { s with lctx := s.lctx.mkLocalDecl fv n ty, vals := s.vals.push (fv, val) }
  pure (.fvar fv)

private def isWire (e : Expr) : Bool := e.isAppOfArity ``Shark.Circuits.wire 2

/-- Strip leading local definitions, naming those that are worth sharing. -/
private partial def peel (y : FVarId) (e : Expr) : LazyM Expr := do
  match e with
  | .mdata _ b => peel y b
  | .letE x ty val b _ =>
    let dep ← depFn y
    if !b.hasLooseBVar 0 then peel y (b.instantiate1 val)
    else if isWire val && dep val then
      peel y (b.instantiate1 (← newVar x ty val))
    else if !dep val || dep ty || isAtomic val || !(← inCtx (bindable ty)) then
      peel y (b.instantiate1 val)
    else
      peel y (b.instantiate1 (← newVar x ty val))
  | _ => pure e

private def getVal (fv : FVarId) : LazyM (Option Expr) := do
  pure (((← get).vals.find? (·.1 == fv)).map (·.2))

private def setVal (fv : FVarId) (v : Expr) : LazyM Unit :=
  modify fun s => { s with vals := s.vals.map fun (g, w) => if g == fv then (g, v) else (g, w) }

/-- Replace a named value by `r` everywhere and simplify field reads. -/
private def substVar (fv : FVarId) (r : Expr) : LazyM Unit := do
  let s ← get
  let f (e : Expr) : MetaM Expr :=
    if e.containsFVar fv then projSimp (e.replaceFVar (.fvar fv) r) else pure e
  let cur ← f s.cur
  let vals ← (s.vals.filter (·.1 != fv)).mapM fun (g, w) => do pure (g, ← f w)
  set { s with cur := cur, vals := vals }

private partial def blockerGo (isVar : FVarId → Bool) (e : Expr) : MetaM (Option FVarId) := do
  match e with
  | .fvar f => pure (if isVar f then some f else none)
  | .proj _ _ b => blockerGo isVar b
  | .mdata _ b => blockerGo isVar b
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    match fn with
    | .const c _ =>
      if let some info ← getProjectionFnInfo? c then
        if h : info.numParams < args.size then return ← blockerGo isVar args[info.numParams]
        return none
      if let some k := evalFirst c then
        if h : k < args.size then return ← blockerGo isVar args[k]
        return none
      if let some minfo ← getMatcherInfo? c then
        for k in [minfo.numParams + 1 : minfo.numParams + 1 + minfo.numDiscrs] do
          if h : k < args.size then
            if let some f ← blockerGo isVar args[k] then return some f
        return none
      if let some (.recInfo ri) := (← getEnv).find? c then
        let k := ri.getMajorIdx
        if h : k < args.size then return ← blockerGo isVar args[k]
        return none
      if isCasesOnRecursor (← getEnv) c then
        if let some (.inductInfo iv) := (← getEnv).find? c.getPrefix then
          let k := iv.numParams + 1 + iv.numIndices
          if h : k < args.size then return ← blockerGo isVar args[k]
      return none
    | .proj .. => blockerGo isVar fn
    | _ => pure none
  | _ => pure none

/-- The named value whose shape the stuck term is waiting for. -/
private def blocker (e : Expr) : LazyM (Option FVarId) := do
  let s ← get
  blockerGo (fun f => s.vals.any (·.1 == f)) e

/-- Evaluate a named value far enough to see whether it is a record. If it
    is, name its fields instead and report progress. -/
private partial def force (y fv : FVarId) : LazyM Bool := do
  let some v0 ← getVal fv | return false
  if isWire v0 then return false
  let name := ((← get).lctx.get! fv).userName
  let mut v ← peel y v0
  let mut fuel := 400
  while fuel > 0 do
    fuel := fuel - 1
    let dep ← depFn y
    match ← inCtx (stepExpr dep v) with
    | some v' => v ← peel y v'
    | none =>
      match ← blocker v with
      | some g =>
        setVal fv v
        if g != fv && (← force y g) then
          let some v' ← getVal fv | return false
          v := v'
        else fuel := 0
      | none => fuel := 0
  setVal fv v
  let dep ← depFn y
  if !dep v || isAtomic v then
    substVar fv v
    return true
  let fn := v.getAppFn
  if let .const c _ := fn then
    if let some (.ctorInfo ci) := (← getEnv).find? c then
      if v.getAppNumArgs == ci.numParams + ci.numFields && ci.numFields > 0 then
        let args := v.getAppArgs
        let mut fields : Array Expr := #[]
        for k in [ci.numParams : args.size] do
          let fk := args[k]!
          let ty ← inCtx (inferType fk)
          let dep ← depFn y
          if isWire fk && dep fk then
            fields := fields.push (← newVar (name.appendIndexAfter (k - ci.numParams + 1)) ty fk)
          else if !dep fk || dep ty || isAtomic fk || !(← inCtx (bindable ty)) then
            fields := fields.push fk
          else
            fields := fields.push (← newVar (name.appendIndexAfter (k - ci.numParams + 1)) ty fk)
        substVar fv (mkAppN fn (args.extract 0 ci.numParams ++ fields))
        return true
  return false

private partial def topo (vals : Array (FVarId × Expr)) (e : Expr) (acc : Array FVarId) :
    Array FVarId :=
  (collectFVars {} e).fvarIds.foldl (init := acc) fun acc f =>
    if acc.contains f then acc else
    match vals.find? (·.1 == f) with
    | none => acc
    | some (_, v) => (topo vals v acc).push f

/-- Evaluate the body under its local definitions, lazily: a definition is
    kept only if the evaluated body still refers to it. -/
private def lazyNormalize (y : FVarId) (body : Expr) : MetaM Expr := do
  let act : LazyM Expr := do
    let e ← peel y body
    modify ({ · with cur := e })
    let mut fuel := 2000
    while fuel > 0 do
      fuel := fuel - 1
      let e := (← get).cur
      if e.isLambda then fuel := 0 else
      let dep ← depFn y
      match ← inCtx (stepExpr dep e) with
      | some e' =>
        let e'' ← peel y e'
        modify ({ · with cur := e'' })
      | none =>
        match ← blocker e with
        | some g => unless ← force y g do fuel := 0
        | none => fuel := 0
    let s ← get
    let order := topo s.vals s.cur #[]
    let mut e := s.cur
    for f in order.reverse do
      let some (_, v) := s.vals.find? (·.1 == f) | continue
      let decl := s.lctx.get! f
      e := .letE decl.userName decl.type v (e.abstract #[.fvar f]) false
    pure e
  act.run' { lctx := ← getLCtx, cur := body }

/-- A mark on the body under a chain of local definitions: it has already
    been evaluated lazily, and sharing its definitions one by one does not
    change that. -/
private def normalKey : Name := `compNormal

private partial def innerMarked (e : Expr) : Bool :=
  match e with
  | .letE _ _ _ b _ => innerMarked b
  | .mdata d _ => d.contains normalKey
  | _ => false

private partial def markInner (e : Expr) : Expr :=
  match e with
  | .letE x t v b nd => .letE x t v (markInner b) nd
  | _ => .mdata (KVMap.empty.insert normalKey (.ofBool true)) e

private def unmark (e : Expr) : Expr :=
  e.replace fun
    | .mdata d b => if d.contains normalKey then some b else none
    | _ => none

private def targetFunction (t : Expr) : MetaM (Array Expr × Expr) := do
  let t := t.consumeMData
  unless t.isAppOf ``Shark.Circuits.PComp do throwError "not a circuit goal{indentExpr t}"
  let args := t.getAppArgs
  let f := args[args.size - 1]!
  if f.isLambda then return (args, f)
  let ty ← whnf (← inferType f)
  let .forallE n d _ _ := ty | throwError "not a function{indentExpr f}"
  return (args, .lam n d (.app f (.bvar 0)) .default)

/-- Fallback step of `comp`: symbolically evaluate the head of the function body. -/
elab "comp_unfold" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let (args, f) ← targetFunction t
  let f' ← lambdaBoundedTelescope f 1 fun xs body => do
    let y := xs[0]!
    match ← stepExpr (fun e => e.containsFVar y.fvarId!) body with
    | some body' => mkLambdaFVars xs body'
    | none =>
      let detail ← match body with
        | .proj _ _ st => pure m!" (a field of{indentExpr (← inferType st)})"
        | _ => pure m!""
      throwError "comp: no rule for{indentExpr body}{detail}"
  let g' ← g.replaceTargetDefEq (mkAppN t.getAppFn (args.set! (args.size - 1) f'))
  replaceMainGoal [g']

/-- Reading a bundle held on a wire at an input-independent position. -/
elab "comp_app" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let (_, f) ← targetFunction t
  let .lam _ _ body _ := f | throwError "comp_app"
  let .app fn arg := body | throwError "comp_app"
  if arg.hasLooseBVars || !fn.hasLooseBVars then throwError "comp_app"
  let head := fn.getAppFn
  let ok ← match head with
    | .bvar _ => pure true
    | .proj .. => pure true
    | .const c _ =>
      match ← getProjectionFnInfo? c with
      | some info =>
        let as := fn.getAppArgs
        pure (if h : info.numParams < as.size then as[info.numParams].hasLooseBVars else false)
      | none => pure false
    | _ => pure false
  unless ok do throwError "comp_app"
  evalTactic (← `(tactic| apply PComp.app))

namespace PComp
theorem byCases {base : Basis} {v : Nat → Nat} {Y B : Type} [Shape Y] [Shape B] {R Q : Poly} {f : Y → B} (c : Prop)
    (h1 : c → PComp base v R f) (h2 : ¬c → PComp base v Q f) : PComp base v (R.add Q) f := by
  by_cases h : c
  · exact (h1 h).weaken Q
  · exact (h2 h).weaken' R

/-- An impossible case needs no circuit. -/
theorem ofFalse {base : Basis} {v : Nat → Nat} {Y B : Type} [Shape Y] [Shape B] {f : Y → B} (h : False) :
    PComp base v (.const 0) f := h.elim

/-- A value computed once and used by what follows. -/
theorem letE {base : Basis} {v : Nat → Nat} {Y A B : Type} [Shape Y] [Shape A] [Shape B]
    {R Q : Poly} {val : Y → A}
    {b : Y → A → B} (hv : PComp base v R val) (hb : PComp base v Q (fun z : Y × A => b z.1 z.2)) :
    PComp base v (((Poly.const 0).add R).add Q) (fun y => b y (val y)) :=
  then_ (pair ident hv) hb

/-- A loop over a fixed list that threads one accumulator. The accumulator is
    computed once per step and shared, so the cost is linear in the length. -/
theorem foldr {base : Basis} {v : Nat → Nat} {Y I Acc : Type} [Shape Y] [Shape Acc]
    {S P Q : Poly} {L : List I}
    {init : Y → Acc} {step : Y → I → Acc → Acc} [len : LenLe v L P]
    (hi : PComp base v Q init)
    (h : ∀ i, PComp base v S (fun z : Y × Acc => step z.1 i z.2)) :
    PComp base v (Q.add (P.mul S)) (fun y => L.foldr (step y) (init y)) := by
  have loop : Computable base (Q.eval v + L.length * S.eval v)
      (fun y => L.foldr (step y) (init y)) := by
    induction L with
    | nil => exact Computable.mono hi (by simp)
    | cons i is ih =>
      have both : PComp base v (.const (Q.eval v + is.length * S.eval v))
          (fun y => (y, is.foldr (step y) (init y))) := by
        have p := PComp.pair (base := base) (v := v) (PComp.ident (A := Y))
          (show PComp base v (.const (Q.eval v + is.length * S.eval v)) _ from ih)
        exact Computable.mono p (by simp [Poly.eval])
      have all := Computable.comp both (h i)
      refine Computable.mono all ?_
      simp only [Poly.eval, List.length_cons, Nat.succ_mul]
      omega
  exact Computable.mono loop
    (by simp only [Poly.eval]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ len.le) _)
end PComp

/-- When evaluation is stuck on a branch whose condition does not depend on
    the input, decide the condition first. -/
elab "comp_bycases" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let (_, f) ← targetFunction t
  let .lam _ _ body _ := f | throwError "comp_bycases"
  let found := body.find? fun e =>
    (e.isAppOf ``dite || e.isAppOf ``ite) && e.getAppNumArgs ≥ 5 && e.hasLooseBVars &&
      !(e.getArg! 1).hasLooseBVars
  let some e := found | throwError "comp_bycases: no input-independent branch"
  let cStx ← Term.exprToSyntax (e.getArg! 1)
  evalTactic (← `(tactic|
    (apply (PComp.byCases $cStx) <;>
      first
        | (intro h; first
            | (apply PComp.ofFalse; contradiction)
            | simp -zeta only [h, Bool.false_eq_true, Bool.true_eq_false, eq_self, ↓reduceDIte,
                ↓reduceIte]
            | skip)
        | skip)))

private def splitOn (lem : Ident) (xE : Expr) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let (_, F) ← targetFunction t
  let body ← kabstract (unmark F) xE
  let f := Expr.lam `x (← inferType xE) body .default
  let fStx ← Term.exprToSyntax f
  let xStx ← Term.exprToSyntax xE
  withConfig (fun c => { c with ctxApprox := true }) do
    evalTactic (← `(tactic| apply ($lem (f := $fStx) (x := $xStx))))

/-- `comp_split lemma x`: analyse the input-independent term `x` with the
    given case lemma, abstracting it from the function in the goal. -/
elab "comp_split " lem:ident x:term : tactic => withMainContext do
  let xE ← instantiateMVars (← elabTerm x none)
  splitOn lem xE

/-- Case rules by type: `comp_casesplit T x` analyses the input-independent
    term `x` of inductive type `T`. Registered by later files. -/
syntax "comp_casesplit " ident term : tactic
macro_rules | `(tactic| comp_casesplit $_ $_) => `(tactic| fail "no case rule")
macro_rules | `(tactic| comp_casesplit Sum $x) => `(tactic| comp_split PComp.sumCases $x)
macro_rules | `(tactic| comp_casesplit Option $x) => `(tactic| comp_split PComp.optionCases $x)
macro_rules | `(tactic| comp_casesplit Bool $x) => `(tactic| comp_split PComp.boolCases $x)

/-- Positions of the arguments whose shape the function at the head inspects. -/
private def inspected (env : Environment) (e : Expr) : List Nat :=
  match e.getAppFn with
  | .const c _ =>
    match Lean.Meta.getMatcherInfoCore? env c with
    | some mi => List.range' (mi.numParams + 1) mi.numDiscrs
    | none =>
      match env.find? c with
      | some (.recInfo ri) => [ri.getMajorIdx]
      | _ =>
        if isCasesOnRecursor env c then
          match env.find? c.getPrefix with
          | some (.inductInfo iv) => [iv.numParams + 1 + iv.numIndices]
          | _ => []
        else match evalFirst c with
          | some k => [k]
          | none => []
  | _ => []

/-- Input-independent values of unknown shape inside an inspected value. A
    built record is searched field by field. -/
private partial def unknownShapes (env : Environment) (m : Expr) (acc : Array Expr) : Array Expr :=
  let m := m.consumeMData
  match m.getAppFn with
  | .const d _ =>
    match env.find? d with
    | some (.ctorInfo ci) =>
      (m.getAppArgs.extract ci.numParams m.getAppNumArgs).foldl
        (fun acc a => unknownShapes env a acc) acc
    | _ => if m.hasLooseBVars || m.hasMVar then acc else acc.push m
  | .lit _ => acc
  | .lam .. => acc
  | _ => if m.hasLooseBVars || m.hasMVar then acc else acc.push m

/-- Input-independent values of unknown shape that the evaluation of `e` is
    waiting for: follow the inspected positions from the head inward. -/
private partial def stuckChain (env : Environment) (e : Expr) (acc : Array Expr) : Array Expr :=
  let e := e.consumeMData
  match e with
  | .proj _ _ s => stuckChain env s acc
  | .letE _ _ _ b _ => stuckChain env b acc
  | .app .. =>
    let args := e.getAppArgs
    match e.getAppFn with
    | .const c _ =>
      match env.getProjectionFnInfo? c with
      | some info =>
        match args[info.numParams]? with
        | some st => stuckChain env st acc
        | none => acc
      | none =>
        (inspected env e).foldl (init := acc) fun acc k =>
          match args[k]? with
          | some m =>
            if !m.hasLooseBVars then unknownShapes env m acc
            else
              let built := match m.consumeMData.getAppFn with
                | .const d _ => (match env.find? d with | some (.ctorInfo _) => true | _ => false)
                | _ => false
              if built then unknownShapes env m acc else stuckChain env m acc
          | none => acc
    | .proj _ _ s => stuckChain env s acc
    | _ => acc
  | _ => acc

/-- Analyse the first candidate that has a case rule. -/
private def splitFirst (cands : Array Expr) : TacticM Unit := do
  let mut seen : Array Expr := #[]
  for m in cands do
    if seen.contains m then continue
    seen := seen.push m
    let ty ← whnf (← inferType m)
    let .const tn _ := ty.getAppFn | continue
    let mS ← Term.exprToSyntax m
    let saved ← saveState
    try
      withoutRecover (evalTactic (← `(tactic| comp_casesplit $(mkIdent tn) $mS)))
      return
    catch _ => saved.restore
  throwError "comp_stuck: nothing to analyse"

/-- When evaluation is stuck on the shape of a value that does not depend on
    the input, consider each shape. -/
elab "comp_stuck" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let (_, f) ← targetFunction t
  let .lam _ _ body _ := f | throwError "comp_stuck"
  splitFirst (stuckChain (← getEnv) body #[])

/-- Rules for a body whose head is the given constant. Registered by later files. -/
syntax "comp_at " ident : tactic
/-- Rules for a body that is itself a function, such as a table over slots. -/
syntax "comp_lam" : tactic
/-- Side conditions such as a list length bound. -/
syntax "comp_side" : tactic
/-- Reading a field of a record that is held on a wire. -/
syntax "comp_read" : tactic

macro_rules | `(tactic| comp_at $_) => `(tactic| fail "no circuit rule")
macro_rules | `(tactic| comp_lam) => `(tactic| fail "no bundle rule")
macro_rules | `(tactic| comp_side) => `(tactic| fail "no side rule")
macro_rules | `(tactic| comp_read) => `(tactic| fail "no field rule")
macro_rules | `(tactic| comp_at Prod.mk) => `(tactic| apply PComp.pair)
macro_rules | `(tactic| comp_at Prod.fst) => `(tactic| apply PComp.fst)
macro_rules | `(tactic| comp_at Prod.snd) => `(tactic| apply PComp.snd)
macro_rules | `(tactic| comp_at dite) => `(tactic| apply PComp.dite)
macro_rules | `(tactic| comp_at ite) => `(tactic| apply PComp.ite)

/-- Apply the rule of a rule-bearing function that sits under a field read. -/
elab "comp_inner" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let (_, f) ← targetFunction t
  let closed := compOpaqueExt.getState (← getEnv)
  let found := f.find? fun e => match e.getAppFn with
    | .const c _ => closed.contains c
    | _ => false
  let some e := found | throwError "comp_inner"
  let .const c _ := e.getAppFn | throwError "comp_inner"
  evalTactic (← `(tactic| comp_at $(mkIdent c)))

private inductive Action where
  | setFn (f : Expr)
  | const
  | ident
  | share (val body : Expr)
  | shareWire (f val body : Expr)
  | stuck (cands : Array Expr)
  | ruleOrShare (c : Name) (val body : Expr)
  | lam
  | fst
  | snd
  | bycases
  | head (c : Option Name)

/-- One step of circuit construction on the main goal. -/
elab "comp_step" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  if t.isForall then
    evalTactic (← `(tactic| intro _))
    return
  unless t.isAppOf ``Shark.Circuits.PComp do
    withoutRecover (evalTactic (← `(tactic| comp_side)))
    return
  let (args, f) ← targetFunction t
  let action ← lambdaBoundedTelescope f 1 fun ys body => do
    let y := ys[0]!
    let dep (e : Expr) : Bool := e.containsFVar y.fvarId!
    let close (b : Expr) : MetaM Expr := mkLambdaFVars ys b
    let body' := body.headBeta
    if body' != body then return Action.setFn (← close body')
    if !dep body then return Action.const
    if body == y then return Action.ident
    match body with
    | .mdata _ b => return Action.setFn (← close b)
    | .letE x ty val b nd =>
      if !b.hasLooseBVar 0 then return Action.setFn (← close (b.instantiate1 val))
      if !innerMarked body then
        let lazy ← lazyNormalize y.fvarId! body
        return Action.setFn (← close (if lazy.isLet then markInner lazy else lazy))
      if isWire val && dep val then
        let inner := val.getArg! 1
        return Action.shareWire (← close (.letE x ty inner b nd)) (← close inner)
          (← close (.lam x ty b .default))
      if !dep val || dep ty || isAtomic val || !(← bindable ty) then
        return Action.setFn (← close (b.instantiate1 val))
      -- A local definition inside the value moves outward, keeping it shared.
      if let .letE z tz a inner nd' := val then
        return Action.setFn (← close (.letE z tz a (.letE x ty inner b nd) nd'))
      -- Evaluate the value towards a record so its fields can be shared one by one.
      let mut v := val
      let mut fuel := 400
      while fuel > 0 do
        match ← stepExpr dep v with
        | some v' =>
          v := v'
          fuel := if v'.isLet then 0 else fuel - 1
        | none => fuel := 0
      if v.isLet then return Action.setFn (← close (.letE x ty v b nd))
      let fn := v.getAppFn
      -- A rule-bearing function is first rewritten by its rule.
      if let .const c _ := fn then
        if (compOpaqueExt.getState (← getEnv)).contains c then
          if v != val then return Action.setFn (← close (.letE x ty v b nd))
          return Action.ruleOrShare c (← close val) (← close (.lam x ty b .default))
      if let .const c _ := fn then
        if let .ctorInfo ci ← getConstInfo c then
          if v.getAppNumArgs == ci.numParams + ci.numFields && ci.numFields > 0 then
            let vargs := v.getAppArgs
            let params := vargs.extract 0 ci.numParams
            let fields := vargs.extract ci.numParams vargs.size
            let rec go (k : Nat) (xs : Array Expr) : MetaM Expr := do
              if h : k < fields.size then
                let fk := fields[k]
                withLetDecl (x.appendIndexAfter (k+1)) (← inferType fk) fk fun xk =>
                  go (k+1) (xs.push xk)
              else
                mkLetFVars xs ((unmark b).instantiate1 (mkAppN (mkAppN fn params) xs))
            return Action.setFn (← close (← go 0 #[]))
      if v != val then return Action.setFn (← close (.letE x ty v b nd))
      if (v.isAppOf ``dite || v.isAppOf ``ite) && v.getAppNumArgs ≥ 5 && !dep (v.getArg! 1) then
        return Action.bycases
      -- A value waiting on an input-independent shape is analysed before it is shared.
      let cands := stuckChain (← getEnv) (v.abstract ys) #[]
      if !cands.isEmpty then return Action.stuck cands
      return Action.share (← close val) (← close (.lam x ty b .default))
    | .lam .. => return Action.lam
    | .proj _ i st =>
      -- A field of a record that is already built is that field.
      if let .const sc _ := st.consumeMData.getAppFn then
        if let .ctorInfo ci ← getConstInfo sc then
          if st.consumeMData.getAppNumArgs == ci.numParams + ci.numFields then
            return Action.setFn (← close (st.consumeMData.getArg! (ci.numParams + i)))
      match body with
      | .proj `Prod 0 _ => return Action.fst
      | .proj `Prod 1 _ => return Action.snd
      | _ => return Action.head none
    | _ =>
      -- A field of a record that is already built is read by evaluation, not by a gate.
      if let .const c _ := body.getAppFn then
        if let some info ← getProjectionFnInfo? c then
          let as := body.getAppArgs
          if h : info.numParams < as.size then
            if let .const sc _ := as[info.numParams].consumeMData.getAppFn then
              if let .ctorInfo _ ← getConstInfo sc then return Action.head none
      return Action.head body.getAppFn.constName?
  match action with
  | .setFn f' =>
    let g' ← g.replaceTargetDefEq (mkAppN t.getAppFn (args.set! (args.size - 1) f'))
    replaceMainGoal [g']
  | .const => evalTactic (← `(tactic| exact PComp.const _))
  | .ident => evalTactic (← `(tactic| exact PComp.ident))
  | .share val body =>
    let vS ← Term.exprToSyntax val
    let bS ← Term.exprToSyntax body
    evalTactic (← `(tactic| apply (PComp.letE (val := $vS) (b := $bS))))
  | .shareWire f' val body =>
    let g' ← g.replaceTargetDefEq (mkAppN t.getAppFn (args.set! (args.size - 1) f'))
    replaceMainGoal [g']
    let vS ← Term.exprToSyntax val
    let bS ← Term.exprToSyntax body
    evalTactic (← `(tactic| apply (PComp.letE (val := $vS) (b := $bS))))
  | .ruleOrShare c val body =>
    -- A rewriting rule restates the function. Any other rule applies to the value alone.
    let saved ← saveState
    try
      withoutRecover (evalTactic (← `(tactic| comp_at $(mkIdent c))))
    catch _ =>
      saved.restore
      let vS ← Term.exprToSyntax val
      let bS ← Term.exprToSyntax body
      evalTactic (← `(tactic| apply (PComp.letE (val := $vS) (b := $bS))))
  | .lam => withoutRecover (evalTactic (← `(tactic| comp_lam)))
  | .fst => evalTactic (← `(tactic| apply PComp.fst))
  | .snd => evalTactic (← `(tactic| apply PComp.snd))
  | .bycases => withoutRecover (evalTactic (← `(tactic| comp_bycases)))
  | .stuck cands =>
    let saved ← saveState
    try splitFirst cands
    catch _ =>
      -- No case rule applies: share the value as it is.
      saved.restore
      let (val, body) ← lambdaBoundedTelescope f 1 fun ys body => do
        let .letE x ty val b _ := body | throwError "comp: expected a local definition"
        pure (← mkLambdaFVars ys val, ← mkLambdaFVars ys (.lam x ty b .default))
      let vS ← Term.exprToSyntax val
      let bS ← Term.exprToSyntax body
      evalTactic (← `(tactic| apply (PComp.letE (val := $vS) (b := $bS))))
  | .head c? =>
    if let some c := c? then
      let saved ← saveState
      try
        withoutRecover (evalTactic (← `(tactic| comp_at $(mkIdent c))))
        return
      catch _ => saved.restore
    withoutRecover (evalTactic (← `(tactic|
      first | assumption | (apply PComp.ofFalse; contradiction) | comp_unfold | comp_app |
        comp_read | comp_inner | comp_bycases | comp_stuck)))

/-- Run a tactic allowing a size chosen outside the current binders to be
    filled in from inside them, provided the result does not mention them. -/
elab "approx " t:tacticSeq : tactic =>
  withConfig (fun c => { c with ctxApprox := true }) (evalTactic t)

/-- Build a circuit for the function in the goal: apply `comp_step` to every
    goal until none makes progress. Goals it cannot finish are left open. -/
elab "comp" : tactic => do
  withConfig (fun c => { c with ctxApprox := true }) do
    let step ← `(tactic| comp_step)
    let mut todo := (← getGoals)
    let mut open_ : Array MVarId := #[]
    while !todo.isEmpty do
      let g := todo.head!
      todo := todo.tail!
      if ← g.isAssigned then continue
      setGoals [g]
      let saved ← saveState
      try
        evalTactic step
        todo := (← getGoals) ++ todo
      catch _ =>
        saved.restore
        open_ := open_.push g
    setGoals (← open_.toList.filterM fun g => do pure !(← g.isAssigned))

end Shark.Circuits
