import Shark.TagSetup
import Shark.Beaver

/-! One data server's additive shares, conditional on an arbitrary fixed
    key tuple, layout, labels, database and query history. The ideal shared
    PRF outputs use a new independent split for every call. Repeated uses
    of a setup coordinate (e.g. a preprocessed dummy share) reuse that share. -/
namespace Shark.SetupShares

open Beaver (Side)

inductive FieldSlot (m : Nat)
  | dbKey | stashKey | padKey
  | dbDummy (i : Fin m) | stashDummy (i : Fin m)
  | dbOutput (i : Fin m) | stashOutput (i : Fin m)
  deriving DecidableEq

/-- Field values in the actual protocol. The padding labels are generated
    under their own key, independently of database and stash labels. -/
def fieldValues (dbKey stashKey padKey : R) (db : Addr n m → R)
    (stash : Fin n → R) (pad : Fin m → R) (q : Trace n m) : FieldSlot m → R
  | .dbKey => dbKey
  | .stashKey => stashKey
  | .padKey => padKey
  | .dbDummy i => db (.inr i)
  | .stashDummy i => pad i
  | .dbOutput i => db (.inl (q i))
  | .stashOutput i => stash (q i)

abbrev Coins (n m : Nat) (R B : Type) :=
  (FieldSlot m → R) × (Addr n m → B) × (Fin m → R)

structure ClientQuery (R : Type) where
  index : R
  coins : R
  first : R
  second : R

structure View (n m : Nat) (R B : Type) where
  field : FieldSlot m → R
  block : Addr n m → B
  query : Fin m → R
  client : Fin m → Option (ClientQuery R)

private def own [Sub A] (side : Side) (value mask : A) :=
  match side with
  | .first => mask
  | .second => value - mask

private def sent [Sub R] (index first : R) : ClientQuery R :=
  ⟨index, first, first, index - first⟩

def real [Sub R] [Sub B] (side : Side) (values : FieldSlot m → R)
    (physical : Addr n m → B) (index : Fin m → R) (corrupt : Fin m → Bool)
    (t : Coins n m R B) : View n m R B where
  field x := own side (values x) (t.1 x)
  block a := own side (physical a) (t.2.1 a)
  query i := own side (index i) (t.2.2 i)
  client i := if corrupt i then some (sent (index i) (t.2.2 i)) else none

/-- The tape directly names the observed data server's uniform shares. At a
    corrupt slot the disclosed index and local query fix both client messages
    and the randomness with which the client constructed them. -/
def simulate [Sub R] (side : Side) (leak : Fin m → Option R) (t : Coins n m R B) :
    View n m R B where
  field := t.1
  block := t.2.1
  query := t.2.2
  client i := (leak i).map fun index => sent index (own side index (t.2.2 i))

private def ownIso [Lean.Grind.CommRing A] (side : Side) (value : A) : Iso A A :=
  match side with
  | .first => Iso.refl _
  | .second => ⟨(value - ·), (value - ·), by intro; grind only, by intro; grind only⟩

def change [Lean.Grind.CommRing R] [Lean.Grind.CommRing B] (side : Side)
    (values : FieldSlot m → R) (physical : Addr n m → B) (index : Fin m → R) :
    Iso (Coins n m R B) (Coins n m R B) :=
  (Iso.pi fun x => ownIso side (values x)).prod
    ((Iso.pi fun a => ownIso side (physical a)).prod (Iso.pi fun i => ownIso side (index i)))

theorem agrees [Lean.Grind.CommRing R] [Lean.Grind.CommRing B] (side : Side)
    (values : FieldSlot m → R) (physical : Addr n m → B) (index : Fin m → R)
    (corrupt : Fin m → Bool) (t : Coins n m R B) :
    simulate side (fun i => if corrupt i then some (index i) else none)
      ((change side values physical index).toFun t) = real side values physical index corrupt t := by
  cases side <;> simp only [simulate, real, change, Iso.pi, Iso.prod, ownIso, Iso.refl, own,
    id_eq, View.mk.injEq, true_and]
  all_goals
    funext i
    cases corrupt i <;> simp [sent] <;> grind only

theorem real_simulates [Lean.Grind.CommRing R] [Lean.Grind.CommRing B] (side : Side)
    (values : FieldSlot m → R) (physical : Addr n m → B) (index : Fin m → R)
    (corrupt : Fin m → Bool) :
    UniformEquivalent (real side values physical index corrupt)
      (simulate (n := n) (B := B) side fun i => if corrupt i then some (index i) else none) :=
  ⟨change side values physical index, agrees side values physical index corrupt⟩

end Shark.SetupShares
