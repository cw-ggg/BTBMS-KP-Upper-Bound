import R5TRTrackSplice
set_option autoImplicit false
namespace R5TRTrack
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Sentence GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open Primrec (fst snd const)
open TBMSY.BTBMS.NER.Raw (Focus locate above run splice loop replace retain insertHigh raised)
open scoped R5KProgram
open R5KProgram (pr_run pr_splice pr_loop pr_insert pr_replace pr_retain)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000


def heightPath (s : Slot) : Route := s.1.1 ++ [(s.1.2,s.2)]

theorem pr_heightPath : Primrec heightPath :=
  Primrec.list_concat.comp (fst.comp fst) ((snd.comp fst).pair snd)

theorem pr_slice : Primrec (fun z : Slot × Addr => z.2.1.take (heightPath z.1).length) :=
  Primrec.list_take.comp (Primrec.list_length.comp (pr_heightPath.comp fst)) (fst.comp snd)

theorem contains (s : Slot) (a : Addr) :
    encode (heightPath s) = encode (a.1.take (heightPath s).length) ↔
      (BTBMS.EntryAddr.mk (address s.1) s.2).Contains (address a) := by
  rw [encode_injective.eq_iff,BTBMS.EntryAddr.Contains,List.prefix_iff_eq_take]; rfl

theorem resolve_true (b : Addr) (q : ℕ) (a : Addr) (e : resolve b q = some a) :
    (address b).resolve 0 q = some (address a) := by
  obtain ⟨o,ho,rfl⟩ := Option.map_eq_some_iff.mp e
  exact ho

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

def InHeight (s a : N) := program pr_heightPath R s = program pr_slice R (R.pair s a)
end

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

def Preserve (s a b q : N) : Prop :=
  program pr_resolve R (R.pair b q) = R.S a →
    program pr_number R a = q ∧ program pr_number R a < program pr_number R b ∧
    (InHeight R s a → InHeight R s b)
end

theorem preserve {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    (facts : Facts M) (s a b q : M.N) : Preserve R s a b q := by
  have tr := transfer facts R (P := fun B z => Preserve B
      (B.left z)
      (B.left (B.right z))
      (B.left (B.right (B.right z)))
      (B.right (B.right (B.right z))))
    (by unfold Preserve; track_pr) (by
    intro z
    unfold Preserve
    try dsimp only
    unfold InHeight
    action_std
    simp only [some_iff,contains]
    intro e
    obtain ⟨hs,hn⟩ := (BTBMS.ColAddr.resolve_spec _ _ _ _).mp (resolve_true _ _ _ e)
    exact ⟨hn,BTBMS.ColAddr.num_lt_of_onStack _ hs,
      fun h => List.IsPrefix.trans h (BTBMS.Closure.onStack_prefix hs)⟩)
    (R.pair s (R.pair a (R.pair b q)))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

def Host (a j b : N) : Prop :=
  InHeight R (R.pair a j) b →
    program pr_resolve R (R.pair b (program pr_number R a)) = R.S a
end

theorem host {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    (facts : Facts M) (a j b : M.N) : Host R a j b := by
  have tr := transfer facts R (P := fun B z => Host B
      (B.left z)
      (B.left (B.right z))
      (B.right (B.right z)))
    (by unfold Host; track_pr) (by
    intro z
    unfold Host
    try dsimp only
    unfold InHeight
    action_std
    simp only [some_iff,contains]
    intro e
    exact congrArg (Option.map tuple) (BTBMS.EntryAddr.resolve_host e))
    (R.pair a (R.pair j b))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

def Collapse (a b q t : N) : Prop :=
  program pr_resolve R (R.pair b q) = R.S a → t < q →
    program pr_resolve R (R.pair a t) = program pr_resolve R (R.pair b t)
end

theorem collapse {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    (facts : Facts M) (a b q t : M.N) : Collapse R a b q t := by
  have tr := transfer facts R (P := fun B z => Collapse B
      (B.left z)
      (B.left (B.right z))
      (B.left (B.right (B.right z)))
      (B.right (B.right (B.right z))))
    (by unfold Collapse; track_pr) (by
    intro z
    unfold Collapse
    try dsimp only
    action_std
    simp only [some_iff]
    intro e h
    exact congrArg (fun x => encode (Option.map tuple x))
      (BTBMS.ColAddr.resolve_of_resolve_lt (resolve_true _ _ _ e) h))
    (R.pair a (R.pair b (R.pair q t)))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr

end
end R5TRTrack
