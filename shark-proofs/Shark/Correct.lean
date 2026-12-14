import Shark.Agreement

/-! Correctness of the execution in `Protocol`: on keys without a label
    collision, the client of every request reconstructs the requested block,
    for every choice of the coins and the seeds. -/
namespace Shark.Protocol
open StashDPF (Tag Word)
open ArithmeticWire (Pair Triple own)

variable {M : Model} (k : Keys M) (s : Seeds M) (c : Coins M) (q : Trace M.n M.m)

/-- The word that the client of request `i` reconstructs from its two replies:
    each data server's share of the selected word, with the pairwise mask
    added by one server and subtracted by the other. -/
def output (L : Lane M) (i : Fin M.m) : Word M.w :=
  let raw := ArithmeticWire.rawWord (flagWord k s c q L i) (stashBlock k s c q L i)
    (readPair k s c q L i) (L.coins.triple i)
  (raw.1 + L.replyMask i) + (raw.2 - L.replyMask i)

private theorem share_total {R : Type} [Lean.Grind.CommRing R] (v a : R) :
    ArithmeticWire.total (share v a) = v := by
  simp only [ArithmeticWire.total, share]; grind only

/-- On collision-free keys every request returns the requested word. -/
theorem output_correct (dgood : Function.Injective (M.db k.db))
    (sgood : Function.Injective (Tags.keyedTable M.stash M.pad (k.stash, k.pad)))
    (L : Lane M) (i : Fin M.m) : output k s c q L i = L.database (q i) := by
  have spec := Sequential.trace_spec M.tagDPF M.wordDPF (dbTag k) (stashTag k) k.layout L.database q
    (inputs k s c q L) (fun _ _ e => dgood (M.store.label_injective e))
    (fun _ _ e => sgood (M.store.label_injective e))
    (fun j => by simp only [inputs, RawEpoch.parts_total, stashPair, share_total])
    (fun j => by simp only [inputs, share_total]) (fun j => by simp only [inputs, share_total])
    (fun j => by simp only [inputs, stashPair, share_total])
    (fun j => by simp only [inputs, share_total])
    (fun j pos => by simp only [inputs, RawEpoch.parts_total, fetched, share_total]) i
  have step : steps k s c q L i =
      Sequential.spec M.tagDPF M.wordDPF (dbTag k) (stashTag k) k.layout q (inputs k s c q L) i :=
    spec.1
  have ans := spec.2
  rw [← step] at ans
  have flag : ArithmeticWire.total (flagWord k s c q L i) =
      if GetCorrect.hit q i then 1 else 0 := by
    have h := congrArg StashDPF.Answer.flagWord ans
    refine Eq.trans h ?_
    cases GetCorrect.hit q i <;> rfl
  have block : ArithmeticWire.total (stashBlock k s c q L i) =
      if GetCorrect.hit q i then L.database (q i) else 0 := by
    have h := congrArg StashDPF.Answer.block ans
    refine Eq.trans h ?_
    cases GetCorrect.hit q i <;> rfl
  have read : ArithmeticWire.total (readPair k s c q L i) =
      shuffledBlock k.layout L.database (k.layout.toFun (accessed q i)) := by
    simp only [readPair, step, Sequential.spec, fetched, share_total, Option.elim]
  have sum : output k s c q L i = ArithmeticWire.total (ArithmeticWire.rawWord
      (flagWord k s c q L i) (stashBlock k s c q L i) (readPair k s c q L i) (L.coins.triple i)) := by
    simp only [output, ArithmeticWire.total]; grind only
  rw [sum, ArithmeticWire.word_correct,
    ArithmeticWire.word_selected (GetCorrect.hit q i) _ _ _ flag, block, read]
  by_cases first : firstAccess q i
  · rw [accessed_of_first _ _ first,
      show GetCorrect.hit q i = false from decide_eq_false (fun n => n first)]
    simp [shuffledBlock, k.layout.left_inv]
  · simp [GetCorrect.hit, first]

/-- The colluding client's view records exactly this value as its output. -/
theorem client_output (side : Beaver.Side) (C : Fin M.m → Bool) (L : Lane M) (i : Fin M.m)
    (cv : ShareClientView M.k M.w) (h : (dataReply side k s c q C L i).2.client = some cv) :
    cv.output = output k s c q L i := by
  simp only [dataReply, ArithmeticWire.wordReal] at h
  split at h
  · cases h; rfl
  · cases h

end Shark.Protocol
