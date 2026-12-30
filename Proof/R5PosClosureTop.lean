import R5PosClosureFixed
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 6200000
noncomputable section
namespace R5Pos.ClosureGraph
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO
open OrdinalBridge.TbmsLower.Beyond (Brick Valid mass_reach op_le)
open scoped Ordinal
open R5Pos.Closure (H diag lower)
open R5Pos.EnumGraph (pair slide_pair Match Controlled)
open R5Pos.Graph (total)
open R5TRExtraComplete (globalWO)
variable {V X Y : Diagram} {m : List Diagram} {a θ β : Ordinal.{0}} {b : Brick}
open R5Pos.Closure (firstVal first_normal first_strict)
open OrdinalBridge.TbmsLower.Beyond (repeat_op)

theorem single_price (v : 0 < V.length) (q : Path D Y) (ny : Y ≠ []) (p : Path D (V ++ block base V [Y])) :
    R (V ++ block base V [Y]) = cost (ω ^ R Y) (R V) := by
  have h : ω ≤ mass [Y] := first_big (m:=[]) q ny
  rw [mass,mass,add_zero] at h
  have e : mass [Y] = 1 + ω ^ R Y := by rw [mass,mass,add_zero,one_add_of_omega0_le h]
  exact (count (by simpa [Valid] using q) e).2 (opow_pos _ omega0_pos).ne' v p

theorem eps (f : firstVal θ = θ) : ω ^ θ = θ := by
  have p := (H θ).pos.trans_eq f
  have h := (congrArg (diag 0) f.symm).trans ((Closure.fp p 0).trans f)
  rw [diag,Closure.zero] at h
  exact (congrArg (ω ^ ·) h.symm).trans (((EnumGraph.match_stage 0).epsilon _ _).trans h)

theorem small_step (v : 0 < V.length) (q : Path D Y) (p : Path D (V ++ block base V [Y]))
    (f : firstVal θ = θ) (u : R V < θ) (h : R Y < θ) : R (V ++ block base V [Y]) < θ := by
  let t := mass [Y] - 1
  have e : mass [Y] = 1 + t := (Ordinal.add_sub_cancel_of_le (Order.one_le_iff_ne_zero.mpr (mass_pos (by simp)).ne')).symm
  have l : t < θ := by
    apply (Ordinal.sub_le_self ..).trans_lt
    rw [mass,mass,add_zero]
    exact ((isNormal_opow one_lt_omega0).strictMono h).trans_eq (eps f)
  have x := Enum.down (F:=H t) ((congrArg (diag t) f.symm).trans ((Closure.fp l 0).trans f))
  have r := (count (by simpa [Valid] using q) e).1.upper v p (a:=R V) (H t).normal.strictMono.le_apply
  have one : 1 < θ := by simpa only [opow_zero,eps f] using (isNormal_opow one_lt_omega0).strictMono ((H θ).pos.trans_eq f)
  have add := isPrincipal_add_omega0_opow θ
  rw [eps f] at add
  exact r.trans_lt (((H t).normal.strictMono (add u one)).trans_eq x)

def floor (b : Brick) (V : Diagram) := V ++ block b V []

def trunk (b : Brick) (V : Diagram) := floor b V ++ EnumGraph.pair (V.length+1) (floor b V).length

def top (b : Brick) (V : Diagram) := trunk b V ++
  [⟨3,[0,1,V.length+1,(floor b V).length+1,(trunk b V).length+1],[]⟩]

def joint (b : Brick) (V : Diagram) (r : Rows (trunk b V)) :=
  socket (floor b V) (EnumGraph.pair (V.length+1) (floor b V).length) r (by simp [EnumGraph.pair])

theorem top_cut (b : Brick) (V : Diagram) : (active (top b V)).pivot = 1 := by rw [top,lastLine];rfl

theorem top_op (p : Path IBLP.D (top b V)) (r : Rows (trunk b V)) (i : ℕ) :
    op (top b V) (i+2) = (joint b V r).rep (i+2) := by
  apply repeat_op _ p _ (top_cut b V)
  · funext i
    rw [top,lastLine]
    cases i with
    | zero => rfl
    | succ i =>
      rw [Link.succ]
      change _ = (trunk b V).length+(i+1)
      simp [Line.ap,Line.minPt,Line.pivot,Line.atN,Line.count];omega
  exact List.dropLast_concat

theorem joint_eq (r : Rows (trunk b V)) (Y : Diagram) : (joint b V r).join Y = V ++ block b V [Y] := by
  rw [show [Y] = [] ++ [Y] from rfl,endSeat]
  exact (seat_join r Y).symm

abbrev jump (a : Ordinal.{0}) := nfp firstVal (Order.succ a)

theorem top_rank (v : 0 < V.length) (p : Path D (top base V)) : R (top base V) = jump (R V) := by
  have g : Path IBLP.D (trunk base V) := p.trans (Path.append _ _)
  have r := (sound030.ofPath g).rows
  let s := joint base V r
  have e (n : ℕ) : s.rep (n+1) = V ++ block base V [s.rep n] := (s.rep_next n).trans (joint_eq r _)
  have path (n : ℕ) : Path IBLP.D (s.rep n) := by
    match n with
    | 0 => exact Path.ofPrefix List.nil_prefix
    | 1 => rw [s.rep_next,show s.rep 0 = [] from rfl,s.join_empty];exact g
    | n+2 =>
      rw [←top_op p r]
      exact p.next _ ((sound030.ofPath p).always _)
  have eq : R (top base V) = ⨆ n : ℕ, R (s.rep (n+2)) := by
    rw [expand_lim (sound030.ofPath p) (by rw [top_cut];decide)]
    exact iSup_congr fun n => congrArg IBLP.Shift.R (top_op p r n)
  have lt (n : ℕ) : R (s.rep (n+2)) < R (top base V) := by
    rw [←top_op p r];exact step_lt (sound030.ofPath p) ⟨by simp [top],_,rfl⟩
  have ne (n : ℕ) : s.rep (n+1) ≠ [] := by rw [e];simp [(List.length_pos_iff.mp v)]
  have step (n : ℕ) : R (s.rep (n+2)) = cost (ω ^ R (s.rep (n+1))) (R V) := by
    have q := path (n+2)
    rw [e] at q ⊢
    exact single_price v (path _) (ne _) q
  have h : R V < jump (R V) := Order.succ_le_iff.mp (le_nfp _ _)
  have f : firstVal (jump (R V)) = jump (R V) := nfp_fp first_normal _
  have small (n : ℕ) : R (s.rep n) < jump (R V) := by
    induction n using Nat.rec with
    | zero => change R [] < _;rw [rank_empty];exact bot_le.trans_lt h
    | succ n ih =>
      have q := path (n+1)
      rw [e] at q ⊢
      exact small_step v (path _) q f h ih
  refine le_antisymm (eq.trans_le (Ordinal.iSup_le fun n => (small _).le)) ?_
  have l : R V < R (top base V) := (cost_gt _ _).trans_eq (step 0).symm |>.trans (lt 0)
  apply nfp_le_fp first_normal.monotone (Order.succ_le_iff.mpr l)
  conv => lhs;rhs;rw [eq]
  rw [first_normal.map_iSup bddAbove_of_small]
  apply Ordinal.iSup_le
  intro n
  apply le_trans _ (lt (n+1)).le
  rw [step (n+1)]
  apply le_trans (first_strict.monotone (right_le_opow _ one_lt_omega0))
  rw [firstVal,Closure.above (opow_pos _ omega0_pos).ne',derivFamily_zero]
  exact nfpFamily_le_fp (f:=lower _) (fun i => (H i.val).continuous.monotone) bot_le
    (fun i => (cost_fixed i.property _).le)

theorem top_gap (v : 0 < V.length) (p : Path D (top base V)) : R V < total ↔ R (top base V) < total := by
  rw [top_rank v p]
  exact ⟨Closure.first_next globalWO,fun l => (Order.succ_le_iff.mp (le_nfp _ _)).trans l⟩

#print axioms top_rank
#print axioms top_gap
end R5Pos.ClosureGraph
