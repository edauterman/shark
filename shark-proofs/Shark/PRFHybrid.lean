import Shark.Games

/-! The joint table games of the epoch follow from ordinary single-key PRF
    security of the three label functions. Each hybrid step replaces one keyed
    function by a uniform table while its adversary samples everything else. -/
namespace Shark.PRFHybrid
open Tags (acceptProbability Table keyedTable)
open Games

/-- One hybrid step's adversary: draw the untouched components `O`, place the
    challenge table among them with `mk`, and run the original distinguisher. -/
def stepAdversary (o : NonemptyEnumeration O) (A : PRFAdversary V) (mk : Tc → O → V) :
    PRFAdversary Tc :=
  ⟨O × A.Coins, pairs o A.coins, fun r tab => A.test r.2 (mk tab r.1)⟩

private def lift (e : Iso A (C × O)) : Iso (A × R) (C × (O × R)) where
  toFun z := ((e.toFun z.1).1, ((e.toFun z.1).2, z.2))
  invFun y := (e.invFun (y.1, y.2.1), y.2.2)
  left_inv z := by simp [e.left_inv]
  right_inv y := by simp [e.right_inv]

/-- The gap between two experiments that differ in one keyed component is a
    single-key PRF advantage. -/
theorem step_eq (kc : NonemptyEnumeration Kc) (tc : NonemptyEnumeration Tc) (F : Kc → Tc)
    (a : NonemptyEnumeration A) (b : NonemptyEnumeration B) (o : NonemptyEnumeration O)
    (adv : PRFAdversary V) (sa : A → V) (sb : B → V) (mk : Tc → O → V)
    (ea : Iso A (Kc × O)) (eb : Iso B (Tc × O))
    (ha : ∀ x, sa x = mk (F (ea.toFun x).1) (ea.toFun x).2)
    (hb : ∀ y, sb y = mk (eb.toFun y).1 (eb.toFun y).2) :
    (acceptProbability a adv.coins sa adv.test - acceptProbability b adv.coins sb adv.test).abs =
      prfAdvantage kc tc F (stepAdversary o adv mk) := by
  have real : acceptProbability a adv.coins sa adv.test =
      acceptProbability kc (pairs o adv.coins) F (fun r tab => adv.test r.2 (mk tab r.1)) :=
    accept_congr a adv.coins kc (pairs o adv.coins) sa adv.test F _ (lift ea)
      (fun x r => by rw [ha]; rfl)
  have ideal : acceptProbability b adv.coins sb adv.test =
      acceptProbability tc (pairs o adv.coins) id (fun r tab => adv.test r.2 (mk tab r.1)) :=
    accept_congr b adv.coins tc (pairs o adv.coins) sb adv.test id _ (lift eb)
      (fun y r => by rw [hb]; rfl)
  rw [real, ideal]
  rfl

private theorem tri (x y z : Rat) : (x-z).abs ≤ (x-y).abs + (y-z).abs := by
  unfold Rat.abs
  split <;> split <;> split <;> grind

private theorem chain3 (x y z a b c : Rat) (h1 : (x-y).abs = a) (h2 : (y-z).abs = b) :
    (x-c).abs ≤ a + b + (z-c).abs := by
  have t1 := tri x y c
  have t2 := tri y z c
  grind only

private theorem chain2 (x y a c : Rat) (h1 : (x-y).abs = a) : (x-c).abs ≤ a + (y-c).abs := by
  have t1 := tri x y c
  grind only

def reassoc : Iso ((X × Y) × Z) (X × (Y × Z)) :=
  ⟨fun x => (x.1.1, (x.1.2, x.2)), fun y => ((y.1, y.2.1), y.2.2), fun _ => rfl, fun _ => rfl⟩
def pullMid : Iso ((X × (Y × Z)) × L) (Y × ((X × Z) × L)) :=
  ⟨fun x => (x.1.2.1, ((x.1.1, x.1.2.2), x.2)), fun y => ((y.2.1.1, (y.1, y.2.1.2)), y.2.2),
   fun _ => rfl, fun _ => rfl⟩
def pullLast : Iso ((X × (Y × Z)) × L) (Z × ((X × Y) × L)) :=
  ⟨fun x => (x.1.2.2, ((x.1.1, x.1.2.1), x.2)), fun y => ((y.2.1.1, (y.2.1.2, y.1)), y.2.2),
   fun _ => rfl, fun _ => rfl⟩
def midOf : Iso (X × (Y × Z)) (Y × (X × Z)) :=
  ⟨fun x => (x.2.1, (x.1, x.2.2)), fun y => (y.2.1, (y.1, y.2.2)), fun _ => rfl, fun _ => rfl⟩
def lastOf : Iso (X × (Y × Z)) (Z × (X × Y)) :=
  ⟨fun x => (x.2.2, (x.1, x.2.1)), fun y => (y.2.1, (y.2.2, y.1)), fun _ => rfl, fun _ => rfl⟩

/-- A uniform table on real and dummy addresses is a pair of independent
    uniform tables. -/
def split : Iso ((Fin n → G) × (Fin m → G)) (Table n m G) where
  toFun x := Sum.elim x.1 x.2
  invFun f := (fun i => f (.inl i), fun i => f (.inr i))
  left_inv _ := rfl
  right_inv f := by funext a; cases a <;> rfl

variable (db : D → Table n m G) (stash : K → Fin n → G) (pad : P → Fin m → G)
  (dK : NonemptyEnumeration D) (kK : NonemptyEnumeration K) (pK : NonemptyEnumeration P)
  (tD : NonemptyEnumeration (Table n m G)) (tS : NonemptyEnumeration (Fin n → G))
  (tP : NonemptyEnumeration (Fin m → G))

/-! ### A data server: all three functions are replaced -/
section Data
variable (lay : NonemptyEnumeration (Layout n m)) (A : PRFAdversary (TagSetup.DataTape n m G))

def dbStep : PRFAdversary (Table n m G) :=
  stepAdversary (pairs (pairs kK pK) lay) A (fun td o => ((td, keyedTable stash pad o.1), o.2))
def stashStep : PRFAdversary (Fin n → G) :=
  stepAdversary (pairs (pairs tD pK) lay) A (fun ts o => ((o.1.1, Sum.elim ts (pad o.1.2)), o.2))
def padStep : PRFAdversary (Fin m → G) :=
  stepAdversary (pairs (pairs tD tS) lay) A (fun tp o => ((o.1.1, Sum.elim o.1.2 tp), o.2))

theorem data_joint (keys : NonemptyEnumeration ((D × (K × P)) × Layout n m))
    (random : NonemptyEnumeration (TagSetup.DataTape n m G)) :
    prfAdvantage keys random (TagSetup.dataKeys db stash pad) A ≤
      prfAdvantage dK tD db (dbStep stash pad kK pK lay A) +
      prfAdvantage kK tS stash (stashStep pad pK tD lay A) +
      prfAdvantage pK tP pad (padStep tD tS lay A) := by
  let s1 : (Table n m G × (K × P)) × Layout n m → TagSetup.DataTape n m G :=
    fun x => ((x.1.1, keyedTable stash pad x.1.2), x.2)
  let s2 : (Table n m G × ((Fin n → G) × P)) × Layout n m → TagSetup.DataTape n m G :=
    fun x => ((x.1.1, Sum.elim x.1.2.1 (pad x.1.2.2)), x.2)
  let s3 : (Table n m G × ((Fin n → G) × (Fin m → G))) × Layout n m → TagSetup.DataTape n m G :=
    fun x => ((x.1.1, Sum.elim x.1.2.1 x.1.2.2), x.2)
  let e1 := pairs (pairs tD (pairs kK pK)) lay
  let e2 := pairs (pairs tD (pairs tS pK)) lay
  let e3 := pairs (pairs tD (pairs tS tP)) lay
  have h1 := step_eq dK tD db keys e1 (pairs (pairs kK pK) lay) A (TagSetup.dataKeys db stash pad) s1
    (fun td o => ((td, keyedTable stash pad o.1), o.2)) reassoc reassoc (fun _ => rfl) (fun _ => rfl)
  have h2 := step_eq kK tS stash e1 e2 (pairs (pairs tD pK) lay) A s1 s2
    (fun ts o => ((o.1.1, Sum.elim ts (pad o.1.2)), o.2)) pullMid pullMid (fun _ => rfl) (fun _ => rfl)
  have h3 := step_eq pK tP pad e2 e3 (pairs (pairs tD tS) lay) A s2 s3
    (fun tp o => ((o.1.1, Sum.elim o.1.2 tp), o.2)) pullLast pullLast (fun _ => rfl) (fun _ => rfl)
  have last : acceptProbability e3 A.coins s3 A.test = acceptProbability random A.coins id A.test :=
    accept_congr e3 A.coins random A.coins s3 A.test id A.test
      ⟨fun z => (((z.1.1.1, split.toFun z.1.1.2), z.1.2), z.2),
       fun y => (((y.1.1.1, split.invFun y.1.1.2), y.1.2), y.2),
       fun z => by simp [split.left_inv], fun y => by simp [split.right_inv]⟩ (fun _ _ => rfl)
  have c := chain3 _ _ _ _ _ (acceptProbability e3 A.coins s3 A.test) h1 h2
  rw [h3] at c
  show (acceptProbability keys A.coins (TagSetup.dataKeys db stash pad) A.test -
    acceptProbability random A.coins id A.test).abs ≤ _
  rw [← last]
  exact c

/-- Joint pseudorandomness of a data server's tables, with the three step
    adversaries as the only ones the single-key assumptions must cover. -/
def dataSecurity (sd : PRFSecurity dK tD db) (ss : PRFSecurity kK tS stash)
    (sp : PRFSecurity pK tP pad) (lay : NonemptyEnumeration (Layout n m))
    (keys : NonemptyEnumeration ((D × (K × P)) × Layout n m))
    (random : NonemptyEnumeration (TagSetup.DataTape n m G)) :
    PRFSecurity keys random (TagSetup.dataKeys db stash pad) where
  admits A := sd.admits (dbStep stash pad kK pK lay A) ∧
    ss.admits (stashStep pad pK tD lay A) ∧ sp.admits (padStep tD tS lay A)
  rate := sd.rate + ss.rate + sp.rate
  secure A h := by
    have j := data_joint db stash pad dK kK pK tD tS tP lay A keys random
    have a := sd.secure _ h.1
    have b := ss.secure _ h.2.1
    have c := sp.secure _ h.2.2
    grind only

end Data

/-! ### The shuffler: it keeps its database key and layout -/
section Dealer
variable (dl : NonemptyEnumeration (D × Layout n m))

def dealerStashStep (A : PRFAdversary (TagSetup.DealerTape n m G D)) : PRFAdversary (Fin n → G) :=
  stepAdversary (pairs dl pK) A (fun ts o => (o.1, Sum.elim ts (pad o.2)))
def dealerPadStep (A : PRFAdversary (TagSetup.DealerTape n m G D)) : PRFAdversary (Fin m → G) :=
  stepAdversary (pairs dl tS) A (fun tp o => (o.1, Sum.elim o.2 tp))

theorem dealer_joint (A : PRFAdversary (TagSetup.DealerTape n m G D))
    (keys : NonemptyEnumeration ((D × Layout n m) × (K × P)))
    (random : NonemptyEnumeration (TagSetup.DealerTape n m G D)) :
    prfAdvantage keys random (TagSetup.dealerKeys stash pad) A ≤
      prfAdvantage kK tS stash (dealerStashStep pad pK dl A) +
      prfAdvantage pK tP pad (dealerPadStep tS dl A) := by
  let s1 : (D × Layout n m) × ((Fin n → G) × P) → TagSetup.DealerTape n m G D :=
    fun x => (x.1, Sum.elim x.2.1 (pad x.2.2))
  let s2 : (D × Layout n m) × ((Fin n → G) × (Fin m → G)) → TagSetup.DealerTape n m G D :=
    fun x => (x.1, Sum.elim x.2.1 x.2.2)
  let e1 := pairs dl (pairs tS pK)
  let e2 := pairs dl (pairs tS tP)
  have h1 := step_eq kK tS stash keys e1 (pairs dl pK) A (TagSetup.dealerKeys stash pad) s1
    (fun ts o => (o.1, Sum.elim ts (pad o.2))) midOf midOf (fun _ => rfl) (fun _ => rfl)
  have h2 := step_eq pK tP pad e1 e2 (pairs dl tS) A s1 s2
    (fun tp o => (o.1, Sum.elim o.2 tp)) lastOf lastOf (fun _ => rfl) (fun _ => rfl)
  have last : acceptProbability e2 A.coins s2 A.test = acceptProbability random A.coins id A.test :=
    accept_congr e2 A.coins random A.coins s2 A.test id A.test
      ⟨fun z => ((z.1.1, split.toFun z.1.2), z.2), fun y => ((y.1.1, split.invFun y.1.2), y.2),
       fun z => by simp [split.left_inv], fun y => by simp [split.right_inv]⟩ (fun _ _ => rfl)
  have c := chain2 _ _ _ (acceptProbability e2 A.coins s2 A.test) h1
  rw [h2] at c
  show (acceptProbability keys A.coins (TagSetup.dealerKeys stash pad) A.test -
    acceptProbability random A.coins id A.test).abs ≤ _
  rw [← last]
  exact c

/-- The shuffler's label game from single-key security of the two functions
    it does not hold a key for. -/
def dealerSecurity (ss : PRFSecurity kK tS stash) (sp : PRFSecurity pK tP pad)
    (dl : NonemptyEnumeration (D × Layout n m))
    (keys : NonemptyEnumeration ((D × Layout n m) × (K × P)))
    (random : NonemptyEnumeration (TagSetup.DealerTape n m G D)) :
    PRFSecurity keys random (TagSetup.dealerKeys stash pad) where
  admits A := ss.admits (dealerStashStep pad pK dl A) ∧ sp.admits (dealerPadStep tS dl A)
  rate := ss.rate + sp.rate
  secure A h := by
    have j := dealer_joint stash pad kK pK tS tP dl A keys random
    have a := ss.secure _ h.1
    have b := sp.secure _ h.2
    grind only

variable (lay : NonemptyEnumeration (Layout n m)) (A : PRFAdversary (TagSetup.DataTape n m G))

def collisionDbStep : PRFAdversary (Table n m G) :=
  stepAdversary (pairs lay (pairs kK pK)) A (fun td o => ((td, keyedTable stash pad o.2), o.1))
def collisionStashStep : PRFAdversary (Fin n → G) :=
  stepAdversary (pairs (pairs tD lay) pK) A (fun ts o => ((o.1.1, Sum.elim ts (pad o.2)), o.1.2))
def collisionPadStep : PRFAdversary (Fin m → G) :=
  stepAdversary (pairs (pairs tD lay) tS) A (fun tp o => ((o.1.1, Sum.elim o.2 tp), o.1.2))

/-- Tests on the shuffler's full keyed tables that do not use its key, such
    as the collision test, reduce to all three single-key games. -/
theorem dealer_tables_joint (keys : NonemptyEnumeration ((D × Layout n m) × (K × P)))
    (random : NonemptyEnumeration (TagSetup.DataTape n m G)) :
    prfAdvantage keys random (BlockStore.dealerTables db stash pad) A ≤
      prfAdvantage dK tD db (collisionDbStep stash pad kK pK lay A) +
      prfAdvantage kK tS stash (collisionStashStep pad pK tD lay A) +
      prfAdvantage pK tP pad (collisionPadStep tD tS lay A) := by
  let s1 : (Table n m G × Layout n m) × (K × P) → TagSetup.DataTape n m G :=
    fun x => ((x.1.1, keyedTable stash pad x.2), x.1.2)
  let s2 : (Table n m G × Layout n m) × ((Fin n → G) × P) → TagSetup.DataTape n m G :=
    fun x => ((x.1.1, Sum.elim x.2.1 (pad x.2.2)), x.1.2)
  let s3 : (Table n m G × Layout n m) × ((Fin n → G) × (Fin m → G)) → TagSetup.DataTape n m G :=
    fun x => ((x.1.1, Sum.elim x.2.1 x.2.2), x.1.2)
  let e1 := pairs (pairs tD lay) (pairs kK pK)
  let e2 := pairs (pairs tD lay) (pairs tS pK)
  let e3 := pairs (pairs tD lay) (pairs tS tP)
  have h1 := step_eq dK tD db keys e1 (pairs lay (pairs kK pK)) A (BlockStore.dealerTables db stash pad) s1
    (fun td o => ((td, keyedTable stash pad o.2), o.1)) reassoc reassoc (fun _ => rfl) (fun _ => rfl)
  have h2 := step_eq kK tS stash e1 e2 (pairs (pairs tD lay) pK) A s1 s2
    (fun ts o => ((o.1.1, Sum.elim ts (pad o.2)), o.1.2)) midOf midOf (fun _ => rfl) (fun _ => rfl)
  have h3 := step_eq pK tP pad e2 e3 (pairs (pairs tD lay) tS) A s2 s3
    (fun tp o => ((o.1.1, Sum.elim o.2 tp), o.1.2)) lastOf lastOf (fun _ => rfl) (fun _ => rfl)
  have last : acceptProbability e3 A.coins s3 A.test = acceptProbability random A.coins id A.test :=
    accept_congr e3 A.coins random A.coins s3 A.test id A.test
      ⟨fun z => (((z.1.1.1, split.toFun z.1.2), z.1.1.2), z.2),
       fun y => (((y.1.1.1, y.1.2), split.invFun y.1.1.2), y.2),
       fun z => by simp [split.left_inv], fun y => by simp [split.right_inv]⟩ (fun _ _ => rfl)
  have c := chain3 _ _ _ _ _ (acceptProbability e3 A.coins s3 A.test) h1 h2
  rw [h3] at c
  show (acceptProbability keys A.coins (BlockStore.dealerTables db stash pad) A.test -
    acceptProbability random A.coins id A.test).abs ≤ _
  rw [← last]
  exact c

def dealerTablesSecurity (sd : PRFSecurity dK tD db) (ss : PRFSecurity kK tS stash)
    (sp : PRFSecurity pK tP pad) (lay : NonemptyEnumeration (Layout n m))
    (keys : NonemptyEnumeration ((D × Layout n m) × (K × P)))
    (random : NonemptyEnumeration (TagSetup.DataTape n m G)) :
    PRFSecurity keys random (BlockStore.dealerTables db stash pad) where
  admits A := sd.admits (collisionDbStep stash pad kK pK lay A) ∧
    ss.admits (collisionStashStep pad pK tD lay A) ∧ sp.admits (collisionPadStep tD tS lay A)
  rate := sd.rate + ss.rate + sp.rate
  secure A h := by
    have j := dealer_tables_joint db stash pad dK kK pK tD tS tP lay A keys random
    have a := sd.secure _ h.1
    have b := ss.secure _ h.2.1
    have c := sp.secure _ h.2.2
    grind only

end Dealer
end Shark.PRFHybrid
