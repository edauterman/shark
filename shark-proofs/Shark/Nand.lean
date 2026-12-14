import Shark.Gates

/-! Finite Boolean circuits with fan-out. A circuit starts with its input
    wires and can refer to either constant. Each NAND gate adds one live
    wire. Outputs are a fixed vector of references to wires or constants.
    The three dimensions to bound are input width, output width and size. -/
namespace Shark.Nand

abbrev Bits (n : Nat) := Fin n → Bool

def append {α : Type} (x : Fin n → α) (y : Fin m → α) : Fin (n + m) → α :=
  Fin.addCases x y

@[simp] theorem append_castAdd {α : Type} (x : Fin n → α) (y : Fin m → α) (i : Fin n) :
    append x y (i.castAdd m) = x i := by simp [append]

@[simp] theorem append_natAdd {α : Type} (x : Fin n → α) (y : Fin m → α) (i : Fin m) :
    append x y (i.natAdd n) = y i := by simp [append]

inductive Pin (n : Nat) where
  | fixed (b : Bool)
  | input (i : Fin n)

def Pin.run : Pin n → Bits n → Bool
  | .fixed b, _ => b
  | .input i, x => x i

@[simp] theorem Pin.run_fixed (b : Bool) (x : Bits n) : (fixed b).run x = b := rfl
@[simp] theorem Pin.run_input (i : Fin n) (x : Bits n) : (input i).run x = x i := rfl

inductive Net : Nat → Nat → Type where
  | output {n m} (f : Fin m → Pin n) : Net n m
  | nand {n m} (i j : Pin n) (rest : Net (n+1) m) : Net n m

/-- Prepend a wire by inspecting the index once. Using the induction-based
    `Fin.cases` here would evaluate every earlier index at each nested lookup. -/
def wireCons {α : Type} (x : α) (f : Fin n → α) : Fin (n+1) → α
  | ⟨0, _⟩ => x
  | ⟨i+1, h⟩ => f ⟨i, Nat.lt_of_succ_lt_succ h⟩

@[simp] theorem wireCons_zero {α : Type} (x : α) (f : Fin n → α) : wireCons x f 0 = x := rfl
@[simp] theorem wireCons_succ {α : Type} (x : α) (f : Fin n → α) (i : Fin n) :
    wireCons x f i.succ = f i := rfl

def push (p : Bool × Bits n) : Bits (n+1) := wireCons p.1 p.2

@[simp] def Net.run : {n m : Nat} → Net n m → Bits n → Bits m
  | _, _, .output f, x => fun i => (f i).run x
  | _, _, .nand i j a, x => a.run (push (!(i.run x && j.run x), x))

@[simp] def Net.size : {n m : Nat} → Net n m → Nat
  | _, _, .output _ => 0
  | _, _, .nand _ _ a => 1 + a.size

def Pin.rewire (i : Pin n) (f : Fin n → Pin k) : Pin k :=
  match i with
  | .input j => f j
  | .fixed b => .fixed b

def Pin.shift (i : Pin n) : Pin (n+1) := i.rewire fun j => .input j.succ

def liftPins (f : Fin n → Pin k) : Fin (n+1) → Pin (k+1) :=
  wireCons (.input 0) (fun i => (f i).shift)

/-- Reindex input wires and optionally fix some to constants. -/
def Net.rewire : {n m k : Nat} → Net n m → (Fin n → Pin k) → Net k m
  | _, _, _, .output g, f => .output (fun i => (g i).rewire f)
  | _, _, _, .nand i j a, f => .nand (i.rewire f) (j.rewire f) (a.rewire (liftPins f))

/-- Pass output wires directly to the next circuit. -/
def Net.comp : {n m k : Nat} → Net n m → Net m k → Net n k
  | _, _, _, .output f, b => b.rewire f
  | _, _, _, .nand i j a, b => .nand i j (a.comp b)

/-- Retain some of the original inputs alongside the computed output. -/
def Net.retain : {n m k : Nat} → Net n m → (Fin k → Pin n) → Net n (k+m)
  | _, _, _, .output g, f => .output (append f g)
  | _, _, _, .nand i j a, f => .nand i j (a.retain (fun s => (f s).shift))

/-- Compute both circuits on the same input. -/
def Net.parallel : {n m k : Nat} → Net n m → Net n k → Net n (m+k)
  | _, _, _, .output f, b => b.retain f
  | _, _, _, .nand i j a, b => .nand i j (a.parallel (b.rewire (fun s => .input s.succ)))

@[simp] theorem Pin.run_rewire (i : Pin n) (f : Fin n → Pin k) (x : Bits k) :
    (i.rewire f).run x = i.run (fun j => (f j).run x) := by
  cases i <;> rfl

@[simp] theorem Pin.run_shift (i : Pin n) (b : Bool) (x : Bits n) :
    i.shift.run (push (b, x)) = i.run x := by
  cases i <;> simp [Pin.shift, Pin.rewire, push]

private theorem lift_run (f : Fin n → Pin k) (b : Bool) (x : Bits k) :
    (fun j => (liftPins f j).run (push (b, x))) =
    push (b, fun i => (f i).run x) := by
  funext j
  cases j using Fin.cases
  · simp [liftPins, push]
  · simp only [liftPins, wireCons_succ, Pin.run_shift]
    simp [push]

@[simp] theorem Net.run_rewire (a : Net n m) (f : Fin n → Pin k) (x : Bits k) :
    (a.rewire f).run x = a.run (fun i => (f i).run x) := by
  induction a generalizing k with
  | output g => simp [rewire]
  | nand i j a ih => simp only [rewire, run, ih, lift_run, Pin.run_rewire]

@[simp] theorem Net.size_rewire (a : Net n m) (f : Fin n → Pin k) :
    (a.rewire f).size = a.size := by
  induction a generalizing k with
  | output => rfl
  | nand i j a ih => simp [rewire, ih]

@[simp] theorem Net.run_comp (a : Net n m) (b : Net m k) (x : Bits n) :
    (a.comp b).run x = b.run (a.run x) := by
  induction a with
  | output => simp [comp]
  | nand i j a ih => simp [comp, ih]

@[simp] theorem Net.size_comp (a : Net n m) (b : Net m k) :
    (a.comp b).size = a.size + b.size := by
  induction a with
  | output => simp [comp]
  | nand i j a ih => simp [comp, ih, Nat.add_assoc]

@[simp] theorem Net.run_retain (a : Net n m) (f : Fin k → Pin n) (x : Bits n) :
    (a.retain f).run x = append (fun i => (f i).run x) (a.run x) := by
  induction a with
  | output g =>
    funext j
    cases j using Fin.addCases <;> simp [retain]
  | nand i j a ih => simp [retain, ih]

@[simp] theorem Net.size_retain (a : Net n m) (f : Fin k → Pin n) :
    (a.retain f).size = a.size := by
  induction a with
  | output => rfl
  | nand i j a ih => simp [retain, ih]

@[simp] theorem Net.run_parallel (a : Net n m) (b : Net n k) (x : Bits n) :
    (a.parallel b).run x = append (a.run x) (b.run x) := by
  induction a with
  | output => simp [parallel]
  | nand i j a ih => simp [parallel, ih, push]

@[simp] theorem Net.size_parallel (a : Net n m) (b : Net n k) :
    (a.parallel b).size = a.size + b.size := by
  induction a with
  | output => simp [parallel]
  | nand i j a ih => simp [parallel, ih, Nat.add_assoc]

open Circuits

private theorem pin_free (B : Basis) (i : Pin n) : Computable B 0 i.run := by
  cases i with
  | input j => exact ⟨.app j, rfl, Nat.le_refl _⟩
  | fixed b => exact ⟨.const b, rfl, Nat.le_refl _⟩

private theorem push_free (B : Basis) (n : Nat) : Computable B 0 (push (n := n)) := by
  let f : Fin (n+1) → Circuit B (Bool × Bits n) Bool :=
    Fin.cases .fst (fun i => .comp .snd (.app i))
  refine ⟨.pi f, ?_, ?_⟩
  · funext x i
    cases i using Fin.cases <;> simp [Circuit.eval, f, push]
  · have e : (fun i => (f i).size) = fun _ => 0 := by
      funext i
      cases i using Fin.cases <;> simp [f, Circuit.size]
    simp [Circuit.size, e, List.map_const']

/-- Every NAND net is expressible in a typed basis containing AND and NOT.
    The typed circuit uses each intermediate result as often as the net does. -/
theorem net_compiles {B : Basis} {v : Nat → Nat} (ops : BoolOps B v) (a : Net n m) :
    Computable B (a.size * (v 0 + v 0)) a.run := by
  induction a with
  | @output n m f =>
    have wired : Computable B (m * 0) (Net.output f).run :=
      PComp.pi (v := fun _ => m) (R := .const 0) (f := (Net.output f).run)
        0 (Nat.le_refl m) (fun j => pin_free B (f j))
    exact wired.mono (by simp)
  | @nand n m i j a ih =>
    obtain ⟨ci, ei, si⟩ := pin_free B i
    obtain ⟨cj, ej, sj⟩ := pin_free B j
    obtain ⟨g, eg, cg⟩ := ops.and
    obtain ⟨h, eh, ch⟩ := ops.not
    have front : Computable B (v 0 + v 0) (fun x : Bits n => (!(i.run x && j.run x), x)) := by
      refine ⟨.pair (.comp (.comp (.pair ci cj) (.gate g)) (.gate h)) .id, ?_, ?_⟩
      · simp only [Circuit.eval, ei, ej, eg, eh]
      · simp only [Circuit.size]
        omega
    have assembled := (front.comp (push_free B n)).comp ih
    simp only [Net.size, Nat.add_mul, Nat.one_mul]
    exact assembled.mono (by omega)

end Shark.Nand
