import R5PosIterGraph
/-! 三行一组的原版极限，严格下界和统一排除。 -/
set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 25000000
noncomputable section
namespace R5Pos.IterGraph
open IBLP IBLP.WF030 IBLP.Shift OrdinalBridge
open OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
open R5Pos.Graph (total)
open R5TRExtraComplete (globalWO)
open R5Pos.Iter (eps zetaAbove zetaLimit)
open IBLP.Shift.TR (latch series)
open scoped Ordinal
variable {X A Y : Diagram}

def triple (X : Diagram) := TbmsLower.Ladder.block X 1 ++ [⟨1,[X.length+1,X.length+3],[]⟩]

def ladder (X : Diagram) := latch X (triple X)

theorem triple_eq (X : Diagram) : X ++ triple X = crown X := by
  rw [crown_eq];simp [triple,TbmsLower.Ladder.block,closedTop,after]

theorem ladder_eq (X : Diagram) : ladder X = crown X ++ [⟨1,[X.length+1,X.length+4],[]⟩] := by
  rw [ladder,TR.latch,triple_eq];simp [crown_eq,closedTop,after,TR.link]

theorem stages (p : Path D (ladder X)) (m : ℕ) : Path D (series X (triple X) m) := by
  match m with
  | 0 => exact (p.trans (Path.append _ _)).trans (Path.append _ _)
  | 1 => rw [TR.series_one];exact p.trans (Path.append _ _)
  | j+2 => rw [←TR.full_latch p];exact p.next _ ((sound030.ofPath p).always _)

theorem next_stage (l : 0 < X.length) (m : ℕ) :
    series X (triple X) (m+1) = crown (series X (triple X) m) := by
  let V := series X (triple X) m
  rw [TR.series,TR.tile,←triple_eq]
  apply congrArg (_ ++ ·)
  have r : V.length = X.length + m * (triple X).length := TR.series_len ..
  change (TbmsLower.Ladder.block X 1 ++ [Line.mk 1 [X.length+1,X.length+3] []]).map (pushLine (TR.slide (X.length+1) (triple X).length m)) = triple V
  rw [List.map_append,TbmsLower.Ladder.move (X:=V) l _ _ r]
  simp [triple,r,pushLine,TR.slide,show ¬ X.length+3<X.length+1 by omega]
  omega

theorem climbing (a : Ordinal.{0}) : StrictMono (fun j : ℕ => zetaLimit^[j] a) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [Function.iterate_succ_apply']
  exact (rising _ (show 0<1 by decide)).trans_le (Ordinal.le_iSup _ 1)

theorem ladder_rank (p : Path D (ladder X)) (ne : X ≠ []) : R (ladder X) = Iter.twiceLimit (R X) := by
  have h (m : ℕ) : R (series X (triple X) m) = zetaLimit^[m] (R X) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have a := stages p (m+1)
      rw [next_stage (List.length_pos_iff.mpr ne)] at a ⊢
      rw [price a (List.ne_nil_of_length_pos (by rw [TR.series_len];have := List.length_pos_iff.mpr ne;omega)),ih,
        Function.iterate_succ_apply']
  rw [ladder,TR.limit_latch p]
  apply le_antisymm <;> apply Ordinal.iSup_le
  · intro j;rw [h];exact Ordinal.le_iSup _ (j+2)
  intro j
  apply le_trans _ (Ordinal.le_iSup _ j)
  rw [h];exact (climbing _ (show j < j+2 by omega)).le

theorem exclusion (p : Path D (ladder X)) (ne : X ≠ []) :
    R X < total ↔ R (ladder X) < total := by
  rw [ladder_rank p ne]
  exact ⟨Iter.strict globalWO,fun h => (Ordinal.le_iSup (fun j : ℕ => zetaLimit^[j] (R X)) 0).trans_lt h⟩

def digits := route ++ [1,1,2] ++ List.replicate 19 0 ++ [1,1]

theorem address : fromLimit 0 digits = ladder nested := by
  have h : fromLimit 0 route = closedTop nested ++ [⟨3,[0,1,20,21,22],[]⟩] := by cbv
  have r (s : List ℕ) : fromLimit 0 (route ++ s) = run op (fromLimit 0 route) s := by
    simp [fromLimit,run,List.foldl_append]
  rw [digits,List.append_assoc,List.append_assoc,r,h,ladder_eq,crown_eq];cbv

theorem low : R (crown nested) < R (ladder nested) ∧
    R (ladder nested) = Iter.twiceLimit (R nested) ∧ R (ladder nested) < total ∧ R (ladder nested) < R U := by
  have p : Path D (ladder nested) := by rw [←address];exact R5TriLower.via _
  have a := Graph.bounds
  have lo : R nested < total := a.1.trans (a.2.2.2.1.trans_lt a.2.2.2.2.2.1)
  refine ⟨?_,ladder_rank p (by decide),(exclusion p (by decide)).mp lo,
    (rank_lt_iff p Window.u_path).mpr (by decide +kernel)⟩
  rw [ladder_eq] at p ⊢
  exact proper_lt (sound030.ofPath p) (List.prefix_append ..) (by simp)

theorem forbid (p : Path D X) (lo : R X.dropLast < total) (hi : total ≤ R X)
    (a : A ≠ []) : X ≠ ladder A := by
  rintro rfl
  have q := p
  rw [ladder_eq] at q lo
  rw [List.dropLast_concat] at lo
  exact hi.not_gt ((exclusion p a).mp ((gap (q.trans (Path.append _ _)) a).mpr lo))

#print axioms low
end R5Pos.IterGraph
