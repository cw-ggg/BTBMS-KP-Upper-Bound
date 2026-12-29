import OrdinalBridge.OmegaExit.Result
import R5TriLowerRoom
import OrdinalBridge.CellRanks

/-! 在 030111 上重置双星块，并以第二、第三周期控制闭合。 -/
set_option autoImplicit false
noncomputable section
namespace R5TriLower
open IBLP IBLP.WF030 IBLP.Shift Ordinal OrdinalBridge
open OrdinalBridge.TbmsLower.Higher.Multi R5KBandsIterate
open R5Tbms (Reopen crownRoot reusable_packet)
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

def stem := [3,0,1,1,2,0,0,0] ++ List.replicate 10 1
def branch := [2,0,0,3,0,0,1,2,1,2,1,2,1,2,0,2,0,0,2,0,0,0] ++ List.replicate 12 1
def crowned := J ++ R5Tbms.packet 6
def paired := crowned ++ [⟨2,[0,1,7,19],[]⟩]
def Z := paired ++ lead 7 19 19

theorem words : fromLimit 0 [3,0,1,1,1] = J ∧ fromLimit 0 [3,0,1,1] = U ∧
    fromLimit 0 (stem ++ [2,0,0,0,2,0,0,0,0,0,1]) = diagonal J := by cbv

theorem stem_path : Path IBLP.D (fromLimit 0 stem) := by
  change Path IBLP.D (run op IBLP.D ([1,1,2,0,0,0] ++ List.replicate 10 1))
  exact below_run (.here _) _

theorem via (w : List ℕ) : Path IBLP.D (fromLimit 0 (stem ++ w)) := by
  unfold fromLimit run; rw [List.foldl_append];exact below_run stem_path _

theorem literal : fromLimit 0 (stem ++ branch ++ [2,0,0,0,0,0]) = Z := by cbv

theorem reach : Path IBLP.D Z := by
  rw [←literal,List.append_assoc];exact via _

theorem built : Reopen (R J) crownRoot ((⟨7,[]⟩ : Nested.Key).add 19 20 20) 20 Z := by
  have s : Reopen (R J) crownRoot Nested.blank 0 J := .seed J_path (by decide) le_rfl
  have a : Reopen (R J) crownRoot ⟨7,[]⟩ 7 crowned := s.init
  have b : Reopen (R J) crownRoot ⟨7,[]⟩ 19 paired := a.next (.inl (.pair _ _ (by decide)))
  exact b.next (.inl (.triple _ _ _ (by decide)))

theorem bound : R Z < A := by
  obtain ⟨_,l,h⟩ := room (YNext.Omega.J_upper.trans_lt (start ord))
  exact (h built reusable_packet reach).trans_lt l

theorem old : R J < diagonalRank (R J) ∧ diagonalRank (R J) < R Z ∧ R Z < R U := by
  have p : Path IBLP.D (diagonal J) := words.2.2 ▸ via [2,0,0,0,2,0,0,0,0,0,1]
  rw [←diagonal_rank (by decide) p]
  have u : Path IBLP.D U := words.2.1 ▸ below_run (.here IBLP.D) [1,1]
  rw [rank_lt_iff J_path p,rank_lt_iff p reach,rank_lt_iff reach u]
  decide +kernel

theorem step (n : ℕ) : op Z (n+2) = repeatFrom paired 19 (n+2) := by
  have p := reach
  rw [Z,paired] at p ⊢
  have r := (sound030.ofPath (p.trans (Path.append _ _))).rows
  exact Forest.head_op (.triple 7 19 19 (by decide)) (by decide) r p n

theorem exact_rank : R Z = ⨆ n : ℕ, R (repeatFrom paired 19 (n+2)) := by
  rw [expand_lim (sound030.ofPath reach) (by decide)]
  simp_rw [step]

theorem increasing : StrictMono (fun n : ℕ => R (repeatFrom paired 19 (n+2))) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have p := (sound030.ofPath reach).next (n+3)
  rw [step (n+1)] at p
  apply proper_lt p (OmegaExit.rep_prefix _ _ _)
  intro e
  have l := congrArg List.length e
  rw [TR.rep_len,TR.rep_len,show paired.length = 19 from rfl] at l
  omega

theorem position :
    letI := R5TRExtraComplete.globalWO
    R J < diagonalRank (R J) ∧ diagonalRank (R J) < R Z ∧ R Z < R U ∧
    R Z < A ∧ A < typein BTBMS.Std.lt R5KLowerGap.tip ∧
    typein BTBMS.Std.lt R5KLowerGap.tip < type BTBMS.Std.lt := by
  letI := R5TRExtraComplete.globalWO
  exact ⟨old.1,old.2.1,old.2.2,bound,(mass_lt ord).trans (le_self_add.trans_lt ordinary.1),ordinary.2⟩

#print axioms literal
#print axioms old
#print axioms bound
#print axioms exact_rank
#print axioms increasing
#print axioms position
end R5TriLower
