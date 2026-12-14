import Std

namespace Shark

/-- A bijection with an explicit inverse. -/
structure Iso (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

namespace Iso

variable {α β γ δ : Type}

@[ext] theorem ext {e f : Iso α β} (h : ∀ x, e.toFun x = f.toFun x) : e = f := by
  cases e with
  | mk a b left right =>
    cases f with
    | mk c d left' right' =>
      have ac : a = c := funext h
      subst c
      have bd : b = d := funext fun y => calc
        b y = b (a (d y)) := congrArg b (right' y).symm
        _ = d y := left (d y)
      subst d
      rfl

def refl (α : Type) : Iso α α :=
  ⟨id, id, fun _ => rfl, fun _ => rfl⟩

def symm (e : Iso α β) : Iso β α :=
  ⟨e.invFun, e.toFun, e.right_inv, e.left_inv⟩

/-- Apply the first bijection, then the second. -/
def trans (e : Iso α β) (f : Iso β γ) : Iso α γ where
  toFun x := f.toFun (e.toFun x)
  invFun z := e.invFun (f.invFun z)
  left_inv x := by rw [f.left_inv, e.left_inv]
  right_inv z := by rw [e.right_inv, f.right_inv]

/-- Reindex a permutation or bijection tape by a fixed input permutation. -/
def precompPerm (p : Iso α α) : Iso (Iso α β) (Iso α β) where
  toFun e := p.trans e
  invFun e := p.symm.trans e
  left_inv e := by
    apply ext
    intro x
    change e.toFun (p.toFun (p.invFun x)) = e.toFun x
    rw [p.right_inv]
  right_inv e := by
    apply ext
    intro x
    change e.toFun (p.invFun (p.toFun x)) = e.toFun x
    rw [p.left_inv]

/-- Reindex an arbitrary function tape by a fixed input permutation. -/
def precompFun (p : Iso α α) : Iso (α → β) (α → β) where
  toFun f x := f (p.toFun x)
  invFun f y := f (p.invFun y)
  left_inv f := funext fun x => congrArg f (p.right_inv x)
  right_inv f := funext fun x => congrArg f (p.left_inv x)

def pi {ι : Type} {A B : ι → Type} (e : ∀ i, Iso (A i) (B i)) :
    Iso ((i : ι) → A i) ((i : ι) → B i) where
  toFun f i := (e i).toFun (f i)
  invFun f i := (e i).invFun (f i)
  left_inv f := funext fun i => (e i).left_inv (f i)
  right_inv f := funext fun i => (e i).right_inv (f i)

def prod (e : Iso α β) (f : Iso γ δ) : Iso (α × γ) (β × δ) where
  toFun x := (e.toFun x.1, f.toFun x.2)
  invFun y := (e.invFun y.1, f.invFun y.2)
  left_inv x := by simp only [e.left_inv, f.left_inv]
  right_inv y := by simp only [e.right_inv, f.right_inv]

end Iso

/-- A coupling by a bijection of the full randomness spaces. On finite uniform
tapes it gives identical output distributions. -/
def UniformEquivalent {α β O : Type} (f : α → O) (g : β → O) : Prop :=
  ∃ e : Iso α β, ∀ x, g (e.toFun x) = f x

/-- The number of tapes accepted by any Boolean observer agrees for any two
complete duplicate-free tape enumerations, regardless of their order. -/
theorem UniformEquivalent.eventCount_eq {α β O : Type} {f : α → O} {g : β → O}
    (h : UniformEquivalent f g) (xs : List α) (ys : List β)
    (hx : xs.Nodup) (hy : ys.Nodup) (allX : ∀ x, x ∈ xs) (allY : ∀ y, y ∈ ys)
    (event : O → Bool) :
    xs.countP (fun x => event (f x)) = ys.countP (fun y => event (g y)) := by
  obtain ⟨e, agrees⟩ := h
  have mappedNodup : (xs.map e.toFun).Nodup :=
    hx.map e.toFun fun a b hab eq => hab <| calc
      a = e.invFun (e.toFun a) := (e.left_inv a).symm
      _ = e.invFun (e.toFun b) := congrArg e.invFun eq
      _ = b := e.left_inv b
  have perm : (xs.map e.toFun).Perm ys := by
    apply (List.perm_ext_iff_of_nodup mappedNodup hy).mpr
    intro y
    exact ⟨fun _ => allY y, fun _ => List.mem_map.mpr
      ⟨e.invFun y, allX (e.invFun y), e.right_inv y⟩⟩
  simpa only [List.countP_map, Function.comp_def, agrees] using
    perm.countP_eq (fun y => event (g y))

end Shark
