import R5PosUniformPrice
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 15000000
noncomputable section
namespace R5Pos.Uniform.Scale
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO
open OrdinalBridge.TbmsLower.Beyond (Brick Valid mass_reach op_le)
open scoped Ordinal
open R5Pos.Enum (Base)
open R5Pos.EnumGraph (pair slide_pair Match Controlled)
open R5Pos.Graph (total)
open R5TRExtraComplete (globalWO)
variable {V X Y : Diagram} {m : List Diagram} {a θ β : Ordinal.{0}} {b : Brick}
open ClosureGraph (block asBrick seat_step block_strict mass_pos empty_seat)
variable (S : Scale)
open ClosureGraph (top trunk joint joint_eq top_op top_cut)

abbrev jump (a : Ordinal.{0}) := nfp S.firstVal (Order.succ a)

theorem jump_gt (a : Ordinal.{0}) : a < S.jump a := Order.succ_le_iff.mp (le_nfp _ _)

theorem diag_of_first {x : Ordinal.{0}} (f : S.firstVal x = x) (l : θ < x) : S.diag θ x = x :=
  (congrArg (S.diag θ) f.symm).trans ((S.fp l 0).trans f)

theorem eps {x : Ordinal.{0}} (ok : Match b (S.H θ)) (f : S.firstVal x = x) (l : θ < x) : ω ^ x = x := by
  have e := S.diag_of_first f l
  exact (congrArg (ω ^ ·) e.symm).trans ((ok.epsilon _ _).trans e)

theorem first_le (h : θ ≠ 0) (a : Ordinal.{0}) : S.firstVal θ ≤ S.cost θ a := by
  rw [firstVal,S.above h,derivFamily_zero]
  exact nfpFamily_le_fp (f:=S.lower θ) (fun i => (S.H i.val).continuous.monotone) bot_le
    (fun i => (S.cost_fixed i.property _).le)

theorem index_le (t a : Ordinal.{0}) : t ≤ S.cost t a := by
  by_cases h : t = 0
  · rw [h];exact bot_le
  exact S.first_strict.le_apply.trans (S.first_le h _)

theorem small_step (ok : Match b (S.H θ)) (v : 0 < V.length) (q : Path D Y)
    (p : Path D (V ++ block b V [Y])) (f : S.firstVal β = β) (j : θ < β) (u : R V < β) (h : R Y < β) :
    R (V ++ block b V [Y]) < β := by
  have ep := S.eps ok f j
  have add := isPrincipal_add_omega0_opow β
  rw [ep] at add
  have l : θ+mass [Y] < β := by
    apply add j; rw [mass,mass,add_zero]
    exact ((isNormal_opow one_lt_omega0).strictMono h).trans_eq ep
  have x := Enum.down (F:=S.H _) (S.diag_of_first f l)
  have r := (S.evaluate ok (m:=[Y]) (by simpa [Valid] using q)).1.upper v p (a:=R V) (S.H _).normal.strictMono.le_apply
  have one : 1 < β := by simpa only [opow_zero,ep] using (isNormal_opow one_lt_omega0).strictMono ((S.H β).pos.trans_eq f)
  exact r.trans_lt (((S.H _).normal.strictMono (add u one)).trans_eq x)

theorem top_rank (ok : Match b (S.H θ)) (v : 0 < V.length) (p : Path D (top b V)) : R (top b V) = S.jump (max θ (R V)) := by
  have g : Path IBLP.D (trunk b V) := p.trans (Path.append _ _)
  have r := (sound030.ofPath g).rows
  let s := joint b V r
  have e (n : ℕ) : s.rep (n+1) = V ++ block b V [s.rep n] := (s.rep_next n).trans (joint_eq r _)
  have path (n : ℕ) : Path IBLP.D (s.rep n) := by
    match n with
    | 0 => exact Path.ofPrefix List.nil_prefix
    | 1 => rw [s.rep_next,show s.rep 0 = [] from rfl,s.join_empty];exact g
    | n+2 =>
      rw [←top_op p r]
      exact p.next _ ((sound030.ofPath p).always _)
  have eq : R (top b V) = ⨆ n : ℕ, R (s.rep (n+2)) := by
    rw [expand_lim (sound030.ofPath p) (by rw [top_cut];decide)]
    exact iSup_congr fun n => congrArg IBLP.Shift.R (top_op p r n)
  have lt (n : ℕ) : R (s.rep (n+2)) < R (top b V) := by
    rw [←top_op p r];exact step_lt (sound030.ofPath p) ⟨by simp [top],_,rfl⟩
  have step (n : ℕ) : R (s.rep (n+1)) = S.cost (θ+mass [s.rep n]) (R V) := by
    have q := path (n+1)
    rw [e] at q ⊢
    exact (S.evaluate ok (by simpa [Valid] using path n)).2 (by simp) v q
  obtain ⟨j,h⟩ := max_lt_iff.mp (S.jump_gt (max θ (R V)))
  have f := nfp_fp S.first_normal (Order.succ (max θ (R V)))
  have small (n : ℕ) : R (s.rep n) < S.jump (max θ (R V)) := by
    induction n using Nat.rec with
    | zero => change R [] < _;rw [rank_empty];exact bot_le.trans_lt h
    | succ n ih =>
      have q := path (n+1)
      rw [e] at q ⊢
      exact S.small_step ok v (path _) q f j h ih
  refine le_antisymm (eq.trans_le (Ordinal.iSup_le fun n => (small _).le)) ?_
  have l : max θ (R V) < R (top b V) := by
    apply lt_of_le_of_lt _ (lt 0)
    rw [step 1]
    exact max_le (le_self_add.trans (S.index_le _ _)) (S.cost_gt _ _).le
  apply nfp_le_fp S.first_normal.monotone (Order.succ_le_iff.mpr l)
  conv => lhs;rhs;rw [eq]
  rw [S.first_normal.map_iSup bddAbove_of_small]
  apply Ordinal.iSup_le
  intro n
  apply le_trans _ (lt (n+1)).le
  rw [step (n+2)]
  refine (S.first_strict.monotone ?_).trans (S.first_le (mass_pos (m:=[s.rep (n+2)]) (by simp) |>.trans_le le_add_self).ne' _)
  rw [mass,mass,add_zero]
  exact (right_le_opow _ one_lt_omega0).trans le_add_self

#print axioms top_rank
end R5Pos.Uniform.Scale
