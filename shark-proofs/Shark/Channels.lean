import Shark.AppendixB
import Shark.PrimitiveCalls

/-! The role-local Appendix B hybrid with the *actual* two incident edge
    seeds disclosed to the observer. Only the opposite edge may be replaced
    by an independent stream. Gold and private-transport wire adapters are
    conditional on the corresponding primitive simulation obligations. -/
namespace Shark.Channels

open AppendixB
open StashDPF (Scheme Tag Word)
open Tags (Table acceptProbability)

inductive Edge | dealerOne | oneTwo | twoDealer

/-- Two incident seeds in predecessor/successor order on the three-party ring.
    A seed may itself be a tuple if the implementation uses independent keys
    for different purposes. -/
structure Known (Seed : Type) where
  prev : Seed
  next : Seed

structure Draw (p w : Nat) where
  rssTag : Tag p
  rssBlock : Word w
  reply : Word w

/-- Use the actual domain separation, counters and seed expansion of the
    instantiation. No randomness or pseudorandomness of these values is needed. -/
abbrev Expand (m p w : Nat) (Seed : Type) := Edge → Seed → Fin m → Draw p w

variable (T : Scheme (Tag p) (Tag p)) (W : Scheme (Tag p) (Word w))

def pinData (s : Beaver.Side) (expand : Expand m p w Seed) (seeds : Known Seed)
    (u : DataCoins T W n m k) : DataCoins T W n m k :=
  {u with slots := fun i =>
    let prev := expand (match s with | .first => .dealerOne | .second => .oneTwo) seeds.prev i
    let next := expand (match s with | .first => .oneTwo | .second => .twoDealer) seeds.next i
    let old := u.slots i
    {old with tagRSS := {old.tagRSS with prev := prev.rssTag, next := next.rssTag}
              rowRSS := {old.rowRSS with prev := prev.rssBlock, next := next.rssBlock}
              responseMask := match s with | .first => next.reply | .second => prev.reply}}

def pinDealer (expand : Expand m p w Seed) (seeds : Known Seed)
    (u : DealerCoins T W m k) : DealerCoins T W m k :=
  {u with slots := fun i =>
    let prev := expand .twoDealer seeds.prev i
    let next := expand .dealerOne seeds.next i
    let old := u.slots i
    {old with tagRSS := {old.tagRSS with prev := prev.rssTag, next := next.rssTag}
              rowRSS := {old.rowRSS with prev := prev.rssBlock, next := next.rssBlock}}}

/-- First two calls are per-query. The pad output is preprocessed at setup for
    public slot `i` and is reused by the later selector. -/
inductive GoldCall (m : Nat) | db (i : Fin m) | stash (i : Fin m) | pad (i : Fin m)
inductive LocalArgument (m k : Nat) | query (own : BitVec k) | publicSlot (i : Fin m)
inductive GoldPort (m k p : Nat)
  | dealer
  | data (keyShare : Tag p) (input : LocalArgument m k) (outputShare : Tag p)

inductive Packet | query (toServer : Beaver.Side) | reply (fromServer : Beaver.Side)
inductive Plain (k w : Nat) | query (share : BitVec k) | reply (share : Word w)

private def corruptPacket (v : ShareClientView k w) : Packet → Plain k w
  | .query .first => .query v.queryFirst
  | .query .second => .query v.querySecond
  | .reply .first => .reply v.replyFirst
  | .reply .second => .reply v.replySecond

/-- The client endpoint discloses both messages when corrupt. A data server
    sees plaintext on its own connection. The shuffler sees only forwarded
    ciphertexts for honest clients when encryption terminates at the data servers. -/
def packetPort (v : ShareView k w) (msg : Packet) : Option (Plain k w) :=
  match v.client with
  | some c => some (corruptPacket c msg)
  | none => match v.server, msg with
    | .first q _ _ _, .query .first | .second q _ _ _, .query .second => some (.query q)
    | .first _ _ _ r, .reply .first | .second _ _ _ r, .reply .second => some (.reply r)
    | _, _ => none

private def goldPort (v : DataEpochView T W n m k G) : GoldCall m → GoldPort m k p
  | .db i => .data v.2.1.localKeys.1 (.query (v.2.2 i).query) (v.2.2 i).dbTag
  | .stash i => .data v.2.1.localKeys.2.1 (.query (v.2.2 i).query) (v.2.2 i).stashTag
  | .pad i => .data v.2.1.localKeys.2.2 (.publicSlot i) (v.2.1.stashDummy i)

/-- A whole-epoch decoder may correlate channel records and retain session
    state. Its explicit arguments exclude remote honest shares and plaintext.
    Independent coins or public setup may be closed over in the decoder. -/
structure Decoder (m k p w : Nat) (Header GoldWire TransportWire : Type) where
  gold : (GoldCall m → GoldPort m k p) → GoldWire
  channel : (Fin m → Packet → Header × Option (Plain k w)) → TransportWire

def attachData (seeds : Known Seed) (headers : Fin m → Packet → H)
    (d : Decoder m k p w H GW TW) (v : DataEpochView T W n m k G) :=
  (seeds, v, d.gold (goldPort T W v),
    d.channel fun i msg => (headers i msg, packetPort (v.2.2 i).output.2 msg))

def attachDealer (seeds : Known Seed) (headers : Fin m → Packet → H)
    (d : Decoder m k p w H GW TW) (v : DealerEpochView T W n m k G D) :=
  (seeds, v, d.gold (fun _ => .dealer),
    d.channel fun i msg => (headers i msg, ((v.2 i).2.2.2.client).map (fun c => corruptPacket c msg)))

variable [DecidableEq G] (pub : Public n k w p G) (db : D → Table n m G)
    (stash : K → Fin n → G) (pad : P → Fin m → G)

/-- A fixed pair of incident seeds remains visible, with all derived masks
    used inside the epoch. Independent external coins can supply the wire
    simulators' randomness and the final observer's randomness. -/
theorem data_bound (s : Beaver.Side) (C : Fin m → Bool) (q : Trace n m)
    (expand : Expand m p w Seed) (seeds : Known Seed) (headers : Fin m → Packet → H)
    (decode : A → Decoder m k p w H GW TW)
    (keys : NonemptyEnumeration (DataKeyTape n m D K P))
    (random : NonemptyEnumeration (TagSetup.DataTape n m G))
    (coins : NonemptyEnumeration (DataCoins T W n m k × A))
    (test : A → Known Seed × DataEpochView T W n m k G × GW × TW → Bool) :
    let leak := disclose C q
    let obs := fun a v => test a (attachData T W seeds headers (decode a) v)
    let prepare := pinData T W s expand seeds
    let P := fun cut => acceptProbability keys coins id fun u kt =>
      obs u.2 (dataHybrid T W pub db stash pad s q leak cut kt (prepare u.1))
    let finish := fun (u : DataCoins T W n m k × A) tags =>
      let c := prepare u.1
      obs u.2 (dataEpoch T W s pub leak tags c.setup c.slots (simulatedLookups T W (party s) c.dpf))
    (P 0 - acceptProbability random coins id (fun u t =>
      obs u.2 (dataSimulator T W pub s leak t (prepare u.1)))).abs ≤
      losses P (4*m) + (TagSetup.tableAdvantage keys random coins (TagSetup.dataKeys db stash pad)
        (fun u t => finish u (TagSetup.dataReal q t)) +
        TagSetup.badProbability random (fun t => TagSetup.collides t.1.2)) := by
  dsimp only
  let leak := disclose C q
  let obs := fun a v => test a (attachData T W seeds headers (decode a) v)
  let prep := pinData (n := n) (k := k) T W s expand seeds
  let P := fun cut => acceptProbability keys coins id fun u kt =>
    obs u.2 (dataHybrid T W pub db stash pad s q leak cut kt (prep u.1))
  let finish := fun (u : DataCoins T W n m k × A) tags =>
    let c := prep u.1
    obs u.2 (dataEpoch T W s pub leak tags c.setup c.slots (simulatedLookups T W (party s) c.dpf))
  have endEq : P (4*m) = acceptProbability keys coins
      (TagSetup.dataReal q ∘ TagSetup.dataKeys db stash pad) finish := by
    simp only [P, dataHybrid, atEnd, acceptProbability, finish, Function.comp_apply, id_eq]
  have ht := TagSetup.data_advantage_bound db stash pad q keys random coins finish
  rw [← endEq] at ht
  have hp := telescope P (4*m)
  let sim := acceptProbability random coins id fun u t => obs u.2 (dataSimulator T W pub s leak t (prep u.1))
  change (P 0 - sim).abs ≤ _
  change (P (4*m) - sim).abs ≤ _ at ht
  have tri : (P 0 - sim).abs ≤ (P 0 - P (4*m)).abs + (P (4*m) - sim).abs := by
    unfold Rat.abs
    split <;> split <;> split <;> grind only
  exact Rat.le_trans tri (Rat.le_trans (Rat.add_le_add_right.mpr hp) (Rat.add_le_add_left.mpr ht))

theorem dealer_bound (C : Fin m → Bool) (q : Trace n m)
    (expand : Expand m p w Seed) (seeds : Known Seed) (headers : Fin m → Packet → H)
    (decode : A → Decoder m k p w H GW TW)
    (keys : NonemptyEnumeration (DealerKeyTape n m D K P))
    (random : NonemptyEnumeration (TagSetup.DealerTape n m G D))
    (coins : NonemptyEnumeration (DealerCoins T W m k × A))
    (test : A → Known Seed × DealerEpochView T W n m k G D × GW × TW → Bool) :
    let leak := disclose C q
    let obs := fun a v => test a (attachDealer T W seeds headers (decode a) v)
    let prepare := pinDealer T W expand seeds
    let P := fun cut => acceptProbability keys coins id fun u kt =>
      obs u.2 (dealerHybrid T W pub db stash pad q leak cut kt (prepare u.1))
    let finish := fun (u : DealerCoins T W m k × A) tags =>
      let c := prepare u.1
      obs u.2 (dealerEpoch T W pub leak tags c.slots (simulatedLookups T W .dealer c.dpf))
    (P 0 - acceptProbability random coins id (fun u t =>
      obs u.2 (dealerSimulator T W pub db leak t (prepare u.1)))).abs ≤
      losses P (4*m) + (TagSetup.tableAdvantage keys random coins (TagSetup.dealerKeys stash pad)
        (fun u t => finish u (TagSetup.dealerReal db q t)) +
        TagSetup.badProbability random (fun t => TagSetup.collides t.2)) := by
  dsimp only
  let leak := disclose C q
  let obs := fun a v => test a (attachDealer T W seeds headers (decode a) v)
  let prep := pinDealer (k := k) T W expand seeds
  let P := fun cut => acceptProbability keys coins id fun u kt =>
    obs u.2 (dealerHybrid T W pub db stash pad q leak cut kt (prep u.1))
  let finish := fun (u : DealerCoins T W m k × A) tags =>
    let c := prep u.1
    obs u.2 (dealerEpoch T W pub leak tags c.slots (simulatedLookups T W .dealer c.dpf))
  have endEq : P (4*m) = acceptProbability keys coins
      (TagSetup.dealerReal db q ∘ TagSetup.dealerKeys stash pad) finish := by
    simp only [P, dealerHybrid, atEnd, acceptProbability, finish, Function.comp_apply, id_eq]
  have ht := TagSetup.dealer_advantage_bound db stash pad q keys random coins finish
  rw [← endEq] at ht
  have hp := telescope P (4*m)
  let sim := acceptProbability random coins id fun u t => obs u.2 (dealerSimulator T W pub db leak t (prep u.1))
  change (P 0 - sim).abs ≤ _
  change (P (4*m) - sim).abs ≤ _ at ht
  have tri : (P 0 - sim).abs ≤ (P 0 - P (4*m)).abs + (P (4*m) - sim).abs := by
    unfold Rat.abs
    split <;> split <;> split <;> grind only
  exact Rat.le_trans tri (Rat.le_trans (Rat.add_le_add_right.mpr hp) (Rat.add_le_add_left.mpr ht))

end Shark.Channels
