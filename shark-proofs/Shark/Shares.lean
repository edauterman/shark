import Shark.Iso
import Std

namespace Shark

/-- The corrupt provider in the single-server model. -/
inductive ShareRole where
  | shuffler | first | second
  deriving DecidableEq, Repr

/-- Independent uniform coins. Addition and subtraction are modulo the word
width. The two widths specify an additive query encoding and one block word. -/
structure ShareTape (q b : Nat) where
  query : BitVec q
  split : BitVec b
  mask : BitVec b
  deriving DecidableEq, Repr

structure ShareClientView (q b : Nat) where
  index : BitVec q
  coins : BitVec q
  queryFirst : BitVec q
  querySecond : BitVec q
  replyFirst : BitVec b
  replySecond : BitVec b
  output : BitVec b
  deriving DecidableEq, Repr

/-- Per-request share messages and state. The shuffler's preprocessing state
is an auxiliary view, carried unchanged in `shares_with_aux` below. -/
inductive ShareServerView (q b : Nat) where
  | shuffler
  | first (query : BitVec q) (beforeMask mask reply : BitVec b)
  | second (query : BitVec q) (beforeMask mask reply : BitVec b)
  deriving DecidableEq, Repr

structure ShareView (q b : Nat) where
  server : ShareServerView q b
  client : Option (ShareClientView q b)
  deriving DecidableEq, Repr

private def clientShares (idx coins : BitVec q) (left right : BitVec b) : ShareClientView q b :=
  ⟨idx, coins, coins, idx - coins, left, right, left + right⟩

/-- The additively shared block after applying opposite masks. -/
theorem masked_reply_reconstructs (block before mask : BitVec b) :
    (before + mask) + ((block - before) - mask) = block := by
  rw [BitVec.sub_sub, BitVec.add_comm, BitVec.sub_add_cancel]

/-- The dealer's view permits an arbitrary first provisional share, including
one correlated with its state, the access history and the query coins. Only the
final mask must be independent of those quantities. For either data server the
ideal MPC interface gives a fresh sharing conditional on its prior view. These
are role-specific hypotheses on the real transcript's marginal distributions. -/
def shareReal (role : ShareRole) (corrupt : Bool) (idx : BitVec q) (block : BitVec b)
    (dealerSplit : BitVec q → BitVec b → BitVec b) (t : ShareTape q b) : ShareView q b :=
  let before := match role with
    | .shuffler => dealerSplit t.query t.split
    | .first | .second => t.split
  let left := before + t.mask
  let right := (block - before) - t.mask
  let server := match role with
    | .shuffler => .shuffler
    | .first => .first t.query before t.mask left
    | .second => .second (idx - t.query) (block - before) t.mask right
  ⟨server, if corrupt then some (clientShares idx t.query left right) else none⟩

/-- On honest requests the simulator draws the observable query and
provisional shares directly. On corrupt requests it also produces the
consistent messages and reconstruction for the client. -/
def shareSim (role : ShareRole) (leak : Option (BitVec q × BitVec b))
    (t : ShareTape q b) : ShareView q b :=
  match leak with
  | none => ⟨match role with
      | .shuffler => .shuffler
      | .first => .first t.query t.split t.mask (t.split + t.mask)
      | .second => .second t.query t.split t.mask (t.split - t.mask), none⟩
  | some (idx, block) =>
    match role with
    | .shuffler => ⟨.shuffler, some (clientShares idx t.query t.mask (block - t.mask))⟩
    | .first => shareReal .first true idx block (fun _ _ => 0) t
    | .second => shareReal .second true idx block (fun _ _ => 0) t

private theorem reflect_twice (x y : BitVec w) : x - (x - y) = y := by
  apply BitVec.sub_eq_iff_eq_add.mpr
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

/-- A permutation of the uniform per-request tape. For the dealer, translation
of the last coordinate absorbs an arbitrary provisional share. For an honest
client with a corrupt second server, use that server's own complementary query
and provisional block shares as the new tape. -/
def shareCoupling (role : ShareRole) (corrupt : Bool) (idx : BitVec q) (block : BitVec b)
    (dealerSplit : BitVec q → BitVec b → BitVec b) : Iso (ShareTape q b) (ShareTape q b) :=
  match role, corrupt with
  | .shuffler, _ => {
      toFun := fun t => { t with mask := t.mask + dealerSplit t.query t.split }
      invFun := fun t => { t with mask := t.mask - dealerSplit t.query t.split }
      left_inv := by intro t; simp [BitVec.add_sub_cancel]
      right_inv := by intro t; simp [BitVec.sub_add_cancel] }
  | .second, false => {
      toFun := fun t => ⟨idx - t.query, block - t.split, t.mask⟩
      invFun := fun t => ⟨idx - t.query, block - t.split, t.mask⟩
      left_inv := by intro t; simp [reflect_twice]
      right_inv := by intro t; simp [reflect_twice] }
  | _, _ => ⟨id, id, fun _ => rfl, fun _ => rfl⟩

/-- Pointwise equality under the uniform-tape bijection. -/
theorem shareReal_eq_sim (role : ShareRole) (corrupt : Bool) (idx : BitVec q) (block : BitVec b)
    (dealerSplit : BitVec q → BitVec b → BitVec b) (t : ShareTape q b) :
    shareReal role corrupt idx block dealerSplit t =
      shareSim role (if corrupt then some (idx, block) else none)
        ((shareCoupling role corrupt idx block dealerSplit).toFun t) := by
  cases role <;> cases corrupt <;>
    simp [shareReal, shareSim, shareCoupling, BitVec.sub_sub, BitVec.add_comm]

/-- Only a corrupt client's index is needed when block contents are public. -/
def shareSimFromIndex (encode : ι → BitVec q) (db : ι → BitVec b) (role : ShareRole)
    (leak : Option ι) (t : ShareTape q b) : ShareView q b :=
  shareSim role (leak.map fun i => (encode i, db i)) t

theorem shareReal_eq_simFromIndex (encode : ι → BitVec q) (db : ι → BitVec b)
    (role : ShareRole) (corrupt : Bool) (i : ι)
    (dealerSplit : BitVec q → BitVec b → BitVec b) (t : ShareTape q b) :
    shareReal role corrupt (encode i) (db i) dealerSplit t =
      shareSimFromIndex encode db role (if corrupt then some i else none)
        ((shareCoupling role corrupt (encode i) (db i) dealerSplit).toFun t) := by
  cases corrupt <;> apply shareReal_eq_sim

/-- Condition on an arbitrary auxiliary view. The fresh final mask is sampled
after the dealer's provisional split has been fixed from this view and its
remaining pre-mask tape. This equality carries the auxiliary view jointly with
the client and server observations. It does not sample the auxiliary view. -/
theorem shares_with_aux (encode : ι → BitVec q) (db : ι → BitVec b)
    (role : ShareRole) (corrupt : Bool) (i : ι) (aux : α)
    (dealerSplit : α → BitVec q → BitVec b → BitVec b) (t : ShareTape q b) :
    (aux, shareReal role corrupt (encode i) (db i) (dealerSplit aux) t) =
      (aux, shareSimFromIndex encode db role (if corrupt then some i else none)
        ((shareCoupling role corrupt (encode i) (db i) (dealerSplit aux)).toFun t)) := by
  rw [shareReal_eq_simFromIndex]

end Shark
