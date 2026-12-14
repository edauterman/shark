import Shark.DPFReduction
import Shark.PRFHybrid

/-! The top-level block-store theorem restated over textbook primitive games.
    Every computational premise is now one of:

    * security of a primitive against a named class of adversaries, and
    * membership in that class of one explicit reduction built from the trial.

    The reductions are definitions in this file. -/
namespace Shark.EndToEnd
open Games
open StashDPF (Lane)
open ChannelsRaw (Coordinates)
open EpochBound (NegligibleRate)
open SecurityTheorem (Role)

variable (x : Parameters)

def dataDpf : Coordinates (AppendixB.DataCoins x.tagDPF x.wordDPF x.n x.m x.k)
    (DPFReduction.Tapes x.tagDPF x.wordDPF x.m) :=
  ⟨fun u => u.dpf, fun u d => {u with dpf := d}, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

def dealerDpf : Coordinates (AppendixB.DealerCoins x.tagDPF x.wordDPF x.m x.k)
    (DPFReduction.Tapes x.tagDPF x.wordDPF x.m) :=
  ⟨fun u => u.dpf, fun u d => {u with dpf := d}, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

section Data
variable (s : Beaver.Side) (e : Instantiation x (.data s)) (t : Trial x (.data s)) (cs : List x.Coin)

def dataPrep := Channels.pinData (n := x.n) (k := x.k) x.tagDPF x.wordDPF s x.expand.scalar x.known

/-- Postprocessing shared by every data-server reduction: extend the control
    transcript to all payload words, run the wire simulator on the fixed
    coins `cs`, and apply the trial's test. -/
def dataSee (u : PackedSecurity.DataExtra x.n x.m x.w x.d × t.Aux)
    (v : AppendixB.DataEpochView x.tagDPF x.wordDPF x.n x.m x.k x.G) : Bool :=
  ConcreteSecurity.observer e.sim (ports x (.data s)) (fun a => t.test a x.known) cs u.2
    (PackedSeedBound.dataExtend x.tagDPF x.wordDPF x.store x.words t.corrupt t.query x.expand x.known s u.1 v)

def dataFinish (k : AppendixB.DataKeyTape x.n x.m x.D x.K x.P)
    (u : AppendixB.DataCoins x.tagDPF x.wordDPF x.n x.m x.k)
    (lookup : AppendixB.Lookup x.m x.p x.w (StashDPF.WireView x.tagDPF x.wordDPF)) :=
  AppendixB.dataEpoch x.tagDPF x.wordDPF s x.store (disclose t.corrupt t.query)
    (TagSetup.dataReal t.query (TagSetup.dataKeys x.db x.stash x.pad k))
    (dataPrep x s u).setup (dataPrep x s u).slots lookup

def dataTarget (k : AppendixB.DataKeyTape x.n x.m x.D x.K x.P) (i : Fin x.m) : StashDPF.Tag x.p :=
  x.store.label (x.stash k.1.2.1 (t.query i))

theorem data_dpf_eq : (challenges x (.data s) e t cs).dpf =
    DPFReduction.cutGame x.tagDPF x.wordDPF (dataDpf x) (dataFinish x s t) (dataTarget x s t)
      (AppendixB.party s) e.keys (PackedSecurity.enumerate t.coins PackedSecurity.assoc)
      (dataSee x s e t cs) := rfl
end Data

section Dealer
variable (e : Instantiation x .dealer) (t : Trial x .dealer) (cs : List x.Coin)

def dealerPrep := Channels.pinDealer (k := x.k) x.tagDPF x.wordDPF x.expand.scalar x.known

def dealerSee (u : PackedSecurity.DealerExtra x.n x.m x.w x.d × t.Aux)
    (v : AppendixB.DealerEpochView x.tagDPF x.wordDPF x.n x.m x.k x.G x.D) : Bool :=
  ConcreteSecurity.observer e.sim (ports x .dealer) (fun a => t.test a x.known) cs u.2
    (PackedSeedBound.dealerExtend x.tagDPF x.wordDPF x.store x.words t.corrupt t.query x.expand x.known u.1 v)

def dealerFinish (k : AppendixB.DealerKeyTape x.n x.m x.D x.K x.P)
    (u : AppendixB.DealerCoins x.tagDPF x.wordDPF x.m x.k)
    (lookup : AppendixB.Lookup x.m x.p x.w (StashDPF.WireView x.tagDPF x.wordDPF)) :=
  AppendixB.dealerEpoch x.tagDPF x.wordDPF x.store (disclose t.corrupt t.query)
    (TagSetup.dealerReal x.db t.query (TagSetup.dealerKeys x.stash x.pad k))
    (dealerPrep x u).slots lookup

def dealerTarget (k : AppendixB.DealerKeyTape x.n x.m x.D x.K x.P) (i : Fin x.m) : StashDPF.Tag x.p :=
  x.store.label (x.stash k.2.1 (t.query i))

theorem dealer_dpf_eq : (challenges x .dealer e t cs).dpf =
    DPFReduction.cutGame x.tagDPF x.wordDPF (dealerDpf x) (dealerFinish x t) (dealerTarget x t)
      .dealer e.keys (PackedSecurity.enumerate t.coins PackedSecurity.assoc)
      (dealerSee x e t cs) := rfl
end Dealer

/-- The single-key DPF adversary for slot `i`, lane `l`. It holds the epoch's
    PRF keys and every coin except the generation coin of the challenged key. -/
noncomputable def dpfAdversary : (r : Role) → Instantiation x r → Trial x r → List x.Coin →
    (i : Fin x.m) → (l : Lane) → l.Coin x.tagDPF x.wordDPF →
    DPFAdversary (StashDPF.Tag x.p) (l.Key x.tagDPF x.wordDPF)
  | .data s, e, t, cs, i, l, c0 =>
    DPFReduction.adversary x.tagDPF x.wordDPF (dataDpf x) (dataFinish x s t) (dataTarget x s t)
      (AppendixB.party s) e.keys (PackedSecurity.enumerate t.coins PackedSecurity.assoc)
      (dataSee x s e t cs) i l c0
  | .dealer, e, t, cs, i, l, c0 =>
    DPFReduction.adversary x.tagDPF x.wordDPF (dealerDpf x) (dealerFinish x t) (dealerTarget x t)
      .dealer e.keys (PackedSecurity.enumerate t.coins PackedSecurity.assoc)
      (dealerSee x e t cs) i l c0

/-- Each of the `4m` hybrid steps of the top-level bound is one single-key
    DPF game played by `dpfAdversary`. -/
theorem dpf_gap (r : Role) (e : Instantiation x r) (t : Trial x r) (cs : List x.Coin)
    (i : Fin x.m) (l : Lane) (gen : NonemptyEnumeration (l.Coin x.tagDPF x.wordDPF))
    (c0 : l.Coin x.tagDPF x.wordDPF) :
    ((challenges x r e t cs).dpf (4*i.val + l.ord) -
      (challenges x r e t cs).dpf (4*i.val + l.ord + 1)).abs =
    laneAdvantage x.tagDPF x.wordDPF l gen (dpfAdversary x r e t cs i l c0) := by
  cases r with
  | data s =>
    rw [data_dpf_eq]
    exact DPFReduction.cut_gap x.tagDPF x.wordDPF (dataDpf x) (dataFinish x s t) (dataTarget x s t)
      (AppendixB.party s) e.keys _ (dataSee x s e t cs) i l (fun _ _ _ => rfl) gen c0
  | dealer =>
    rw [dealer_dpf_eq]
    exact DPFReduction.cut_gap x.tagDPF x.wordDPF (dealerDpf x) (dealerFinish x t) (dealerTarget x t)
      .dealer e.keys _ (dealerSee x e t cs) i l (fun _ _ _ => rfl) gen c0

variable (r : Role)

/-- The seed-expansion distinguisher: run the real epoch with the candidate
    stream on the hidden edge, simulate the Gold and channel wires, test. -/
def prgDistinguisher (e : Instantiation x r) (t : Trial x r) : StreamSpace x r → Rat := fun z =>
  ConcreteSecurity.simulated e.keys (realCoins x r t)
    (fun key tape => rawCore x r e t key ((opposite x r).put tape z)) (ports x r) e.sim
    (fun a => t.test a x.known)

theorem stream_eq (e : Instantiation x r) (t : Trial x r) :
    streamAdvantage x r e t = prgAdvantage e.hidden e.streams (expanded x r) (prgDistinguisher x r e t) :=
  rfl

/-- The keyed tables an epoch draws. A data server's game replaces all three
    functions. The shuffler knows its own database key and layout, so its game
    replaces only the stash and padding functions. -/
def labelExpand : (r : Role) → Key x r → Table x r
  | .data _ => TagSetup.dataKeys x.db x.stash x.pad
  | .dealer => TagSetup.dealerKeys x.stash x.pad

/-- The table distinguisher: finish the epoch on the supplied tables with
    every DPF key already replaced, then test. -/
def labelAdversary : (r : Role) → Instantiation x r → Trial x r → List x.Coin → PRFAdversary (Table x r)
  | .data s, e, t, cs =>
    ⟨_, PackedSecurity.enumerate t.coins PackedSecurity.assoc, fun u tab =>
      dataSee x s e t cs u.2 (AppendixB.dataEpoch x.tagDPF x.wordDPF s x.store
        (disclose t.corrupt t.query) (TagSetup.dataReal t.query tab)
        (dataPrep x s u.1).setup (dataPrep x s u.1).slots
        (AppendixB.simulatedLookups x.tagDPF x.wordDPF (AppendixB.party s) (dataPrep x s u.1).dpf))⟩
  | .dealer, e, t, cs =>
    ⟨_, PackedSecurity.enumerate t.coins PackedSecurity.assoc, fun u tab =>
      dealerSee x e t cs u.2 (AppendixB.dealerEpoch x.tagDPF x.wordDPF x.store
        (disclose t.corrupt t.query) (TagSetup.dealerReal x.db t.query tab)
        (dealerPrep x u.1).slots
        (AppendixB.simulatedLookups x.tagDPF x.wordDPF .dealer (dealerPrep x u.1).dpf))⟩

theorem label_eq (e : Instantiation x r) (t : Trial x r) (cs : List x.Coin) :
    (challenges x r e t cs).label =
      prfAdvantage e.keys e.random (labelExpand x r) (labelAdversary x r e t cs) := by
  cases r <;> rfl

def collisionExpand : (r : Role) → Key x r → TagSetup.DataTape x.n x.m x.G
  | .data _ => TagSetup.dataKeys x.db x.stash x.pad
  | .dealer => BlockStore.dealerTables x.db x.stash x.pad

def collisionTables : (r : Role) → Instantiation x r →
    NonemptyEnumeration (TagSetup.DataTape x.n x.m x.G)
  | .data _, e => e.random
  | .dealer, e => e.collisionTables

/-- A fixed deterministic adversary: does either table contain a repeat? -/
def collisionAdversary : PRFAdversary (TagSetup.DataTape x.n x.m x.G) :=
  ⟨Unit, KeyCollisions.unitCoins, fun _ => KeyCollisions.eitherTable⟩

theorem collision_eq (e : Instantiation x r) :
    collisionTest x r e =
      prfAdvantage e.keys (collisionTables x r e) (collisionExpand x r) (collisionAdversary x) := by
  cases r <;> rfl

theorem negligible_of_le (f g : Nat → Rat) (h : ∀ l, f l ≤ g l) (hg : NegligibleRate g) :
    NegligibleRate f := by
  intro d c
  obtain ⟨N, hN⟩ := hg d c
  refine ⟨N, fun k hk => ?_⟩
  have hp : (0:Rat) ≤ ((k^d : Nat) : Rat) := by exact_mod_cast Nat.zero_le _
  have hc : (0:Rat) ≤ c := by exact_mod_cast Nat.zero_le _
  exact Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right (h k) hp) hc) (hN k hk)

/-- Block-store privacy from primitive security.

    Compared with `packed_epoch_security`, the premises about protocol-specific
    hybrids are gone. What is assumed is that the seed expander is a PRG, the
    keyed label functions are PRFs, and both point functions are single-key
    private, each against a class of adversaries, together with the statement
    that the four reductions defined above stay inside those classes. The Gold
    and transport contracts and the birthday term are unchanged. -/
theorem packed_epoch_security_of_primitives (cfg : Nat → Parameters) (role : Role)
    (inst : ∀ l, Instantiation (cfg l) role)
    (efficient : (∀ l, Trial (cfg l) role) → Prop)
    (slots : ∃ a z : Nat, ∀ l, (cfg l).m ≤ a*(l+1)^z)
    (goldPos : ∀ l, 0 ≤ (inst l).goldError)
    (goldSmall : NegligibleRate (fun l => (inst l).goldError))
    (channelPos : ∀ l, 0 ≤ (inst l).channelError)
    (channelSmall : NegligibleRate (fun l => (inst l).channelError))
    (prg : ∀ l, PRGSecurity (inst l).hidden (inst l).streams (expanded (cfg l) role))
    (prgSmall : NegligibleRate (fun l => (prg l).rate))
    (prgClosed : ∀ t, efficient t → ∀ l,
      (prg l).admits (prgDistinguisher (cfg l) role (inst l) (t l)))
    (dpf : ∀ l, DPFSecurity (cfg l).tagDPF (cfg l).wordDPF)
    (dpfPos : ∀ l, 0 ≤ (dpf l).rate)
    (dpfSmall : NegligibleRate (fun l => (dpf l).rate))
    (dpfClosed : ∀ t, efficient t → ∀ l cs i lane,
      (dpf l).admits lane (dpfAdversary (cfg l) role (inst l) (t l) cs i lane ((dpf l).coin lane)))
    (prf : ∀ l, PRFSecurity (inst l).keys (inst l).random (labelExpand (cfg l) role))
    (prfSmall : NegligibleRate (fun l => (prf l).rate))
    (prfClosed : ∀ t, efficient t → ∀ l cs,
      (prf l).admits (labelAdversary (cfg l) role (inst l) (t l) cs))
    (col : ∀ l, PRFSecurity (inst l).keys (collisionTables (cfg l) role (inst l))
      (collisionExpand (cfg l) role))
    (colSmall : NegligibleRate (fun l => (col l).rate))
    (colClosed : ∀ l, (col l).admits (collisionAdversary (cfg l)))
    (range : NegligibleRate (fun l => SecurityTheorem.birthday (cfg l).toParameters)) :
    ∃ sampler : ∀ l, TapeSimulator (cfg l) role,
      ∀ t, efficient t → (∀ l, WellFormed (cfg l) role (inst l) (t l)) →
        NegligibleRate (fun l =>
          (realProbability (cfg l) role (inst l) (t l) -
            idealProbability (cfg l) role (inst l) (t l) (sampler l)).abs) := by
  apply packed_epoch_security cfg role inst efficient slots goldPos goldSmall channelPos channelSmall
  · intro t ht
    apply negligible_of_le _ (fun l => (prg l).rate) _ prgSmall
    intro l
    rw [stream_eq]
    exact (prg l).secure _ (prgClosed t ht l)
  · intro t ht
    refine ⟨fun l => (dpf l).rate, dpfPos, dpfSmall, ?_⟩
    intro l cs j hj
    obtain ⟨i, lane, rfl⟩ := DPFReduction.cut_cases j _ hj
    dsimp only
    rw [dpf_gap (cfg l) role (inst l) (t l) cs i lane ((dpf l).gen lane) ((dpf l).coin lane)]
    exact (dpf l).lane lane _ (dpfClosed t ht l cs i lane)
  · intro t ht
    refine ⟨fun l => (prf l).rate, prfSmall, fun l cs => ?_⟩
    rw [label_eq]
    exact (prf l).secure _ (prfClosed t ht l cs)
  · apply negligible_of_le _ (fun l => (col l).rate) _ colSmall
    intro l
    rw [collision_eq]
    exact (col l).secure _ (colClosed l)
  · exact range

/-- Ordinary single-key PRF security of the three label functions: the
    database tags, the stash tags and the padding tags. -/
structure LabelSecurity (x : Parameters) where
  dKeys : NonemptyEnumeration x.D
  kKeys : NonemptyEnumeration x.K
  pKeys : NonemptyEnumeration x.P
  dTables : NonemptyEnumeration (Tags.Table x.n x.m x.G)
  sTables : NonemptyEnumeration (Fin x.n → x.G)
  pTables : NonemptyEnumeration (Fin x.m → x.G)
  layouts : NonemptyEnumeration (Layout x.n x.m)
  db : PRFSecurity dKeys dTables x.db
  stash : PRFSecurity kKeys sTables x.stash
  pad : PRFSecurity pKeys pTables x.pad

namespace LabelSecurity
variable {x} (a : LabelSecurity x)

/-- The role's joint table game, derived by the hybrid in `PRFHybrid`. -/
def label : (r : Role) → (e : Instantiation x r) → PRFSecurity e.keys e.random (labelExpand x r)
  | .data _, e => PRFHybrid.dataSecurity x.db x.stash x.pad a.dKeys a.kKeys a.pKeys
      a.dTables a.sTables a.pTables a.db a.stash a.pad a.layouts e.keys e.random
  | .dealer, e => PRFHybrid.dealerSecurity x.stash x.pad a.kKeys a.pKeys a.sTables a.pTables
      a.stash a.pad (pairs a.dKeys a.layouts) e.keys e.random

def collision : (r : Role) → (e : Instantiation x r) →
    PRFSecurity e.keys (collisionTables x r e) (collisionExpand x r)
  | .data _, e => PRFHybrid.dataSecurity x.db x.stash x.pad a.dKeys a.kKeys a.pKeys
      a.dTables a.sTables a.pTables a.db a.stash a.pad a.layouts e.keys e.random
  | .dealer, e => PRFHybrid.dealerTablesSecurity x.db x.stash x.pad a.dKeys a.kKeys a.pKeys
      a.dTables a.sTables a.pTables a.db a.stash a.pad a.layouts e.keys e.collisionTables

end LabelSecurity

private theorem negligible_add (f g : Nat → Rat) (hf : NegligibleRate f) (hg : NegligibleRate g) :
    NegligibleRate (fun l => f l + g l) :=
  EpochBound.negligible_transfer _ f g (fun _ => Rat.le_refl) hf hg

/-- The same theorem with every label assumption in single-key form. The
    computational premises are now a PRG, two single-key-private DPFs and
    three PRFs, each against its own adversary class. -/
theorem packed_epoch_security_single_key (cfg : Nat → Parameters) (role : Role)
    (inst : ∀ l, Instantiation (cfg l) role)
    (efficient : (∀ l, Trial (cfg l) role) → Prop)
    (slots : ∃ a z : Nat, ∀ l, (cfg l).m ≤ a*(l+1)^z)
    (goldPos : ∀ l, 0 ≤ (inst l).goldError)
    (goldSmall : NegligibleRate (fun l => (inst l).goldError))
    (channelPos : ∀ l, 0 ≤ (inst l).channelError)
    (channelSmall : NegligibleRate (fun l => (inst l).channelError))
    (prg : ∀ l, PRGSecurity (inst l).hidden (inst l).streams (expanded (cfg l) role))
    (prgSmall : NegligibleRate (fun l => (prg l).rate))
    (prgClosed : ∀ t, efficient t → ∀ l,
      (prg l).admits (prgDistinguisher (cfg l) role (inst l) (t l)))
    (dpf : ∀ l, DPFSecurity (cfg l).tagDPF (cfg l).wordDPF)
    (dpfPos : ∀ l, 0 ≤ (dpf l).rate)
    (dpfSmall : NegligibleRate (fun l => (dpf l).rate))
    (dpfClosed : ∀ t, efficient t → ∀ l cs i lane,
      (dpf l).admits lane (dpfAdversary (cfg l) role (inst l) (t l) cs i lane ((dpf l).coin lane)))
    (lab : ∀ l, LabelSecurity (cfg l))
    (dbSmall : NegligibleRate (fun l => (lab l).db.rate))
    (stashSmall : NegligibleRate (fun l => (lab l).stash.rate))
    (padSmall : NegligibleRate (fun l => (lab l).pad.rate))
    (labClosed : ∀ t, efficient t → ∀ l cs,
      ((lab l).label role (inst l)).admits (labelAdversary (cfg l) role (inst l) (t l) cs))
    (colClosed : ∀ l, ((lab l).collision role (inst l)).admits (collisionAdversary (cfg l)))
    (range : NegligibleRate (fun l => SecurityTheorem.birthday (cfg l).toParameters)) :
    ∃ sampler : ∀ l, TapeSimulator (cfg l) role,
      ∀ t, efficient t → (∀ l, WellFormed (cfg l) role (inst l) (t l)) →
        NegligibleRate (fun l =>
          (realProbability (cfg l) role (inst l) (t l) -
            idealProbability (cfg l) role (inst l) (t l) (sampler l)).abs) := by
  have three := negligible_add _ _ (negligible_add _ _ dbSmall stashSmall) padSmall
  have two := negligible_add _ _ stashSmall padSmall
  apply packed_epoch_security_of_primitives cfg role inst efficient slots goldPos goldSmall
    channelPos channelSmall prg prgSmall prgClosed dpf dpfPos dpfSmall dpfClosed
    (fun l => (lab l).label role (inst l)) _ labClosed
    (fun l => (lab l).collision role (inst l)) _ colClosed range
  · cases role
    · exact three
    · exact two
  · cases role
    · exact three
    · exact three

end Shark.EndToEnd
