import R5PosTower
import R5PosAddress

/-! 原版图的第二重严格增益。 -/
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 18000000
noncomputable section
namespace R5Pos.TowerGraph
open IBLP IBLP.WF030 IBLP.Shift OrdinalBridge
open OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
open R5Pos.Graph (total ρ fourth)
open R5TRExtraComplete (globalWO)
open scoped Ordinal

def up (X : Diagram) := IBLP.Shift.extra X 0 ++ [⟨1,[X.length+1,X.length+2],[]⟩]
def suffix2 := suffix.dropLast ++ [2,0,0,0,0] ++ List.replicate 7 1 ++ [2] ++ List.replicate 17 0 ++ [1]

theorem address : fromLimit 0 (R5TriLower.stem ++ suffix2) = up nested := by
  let w := suffix.dropLast ++ [2,0,0,0,0] ++ List.replicate 7 1
  have h : fromLimit 0 (R5TriLower.stem ++ w) = after nested := by cbv
  rw [show R5TriLower.stem ++ suffix2 = (R5TriLower.stem ++ w) ++ ([2] ++ List.replicate 17 0 ++ [1]) by rfl]
  unfold fromLimit run at h ⊢
  rw [List.foldl_append,h];cbv

theorem reached : Path D (up nested) := address ▸ R5TriLower.via _

def unitGraph : Diagram := [⟨1,[0,1],[]⟩]
def om := IBLP.Shift.extra unitGraph 0

theorem om_path : Path D om := by
  have u : Path D (after unitGraph) := Path.ofPrefix (by decide)
  rw [show om = op (after unitGraph) 1 by cbv]
  exact below_run u [1]

theorem om_rank : R om = ω := by
  have p : Path D unitGraph := Path.ofPrefix (by decide)
  have q : R unitGraph = 1 := by
    rw [succ_eq (sound030.ofPath p) (by decide) rfl,show unitGraph.dropLast=[] by rfl,
      rank_empty,Order.succ_eq_add_one,zero_add]
  rw [om,Graph.price om_path (by decide),q,one_mul]

theorem price {X : Diagram} (p : Path D (up X)) (ne : X ≠ []) : R (up X) = R X * ω ^ ω := by
  have q := p.trans ((Path.append (IBLP.Shift.extra X 0) _).trans (Path.append X _))
  let s : Link := ⟨X,1,List.length_pos_iff.mpr ne,(sound030.ofPath q).rows⟩
  have e : up X = s.join om := by unfold up IBLP.Shift.extra;rw [List.append_assoc];rfl
  rw [e] at p ⊢
  exact (s.lift_rank rfl (clean q) (sound030.ofPath om_path) (clean om_path)
    (sound030.ofPath p)).trans (by rw [om_rank])

theorem gt_omega : (ω : Ordinal.{0}) < ω ^ ω := by
  simpa only [Ordinal.opow_one] using
    (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono (Ordinal.one_lt_omega0.{0})

theorem bound : R Graph.M < R (up nested) ∧ R (up nested) = R nested * ω ^ ω ∧
    R (up nested) < R U ∧ R (up nested) ≤ ρ fourth * ω ^ ω ∧
    ρ fourth * ω < ρ fourth * ω ^ ω ∧ ρ fourth * ω ^ ω < total := by
  letI := globalWO
  obtain ⟨_,_,_,a,b,c,d,_⟩ := result
  have e : ρ R5KLowerGap.tip < ρ fourth := (Ordinal.typein_lt_typein _).mpr R5KLowerGap.star_lt
  have l : R nested < ρ fourth := a.trans (b.trans (c.trans (d.trans e)))
  have p := rank_pos (sound030.ofPath np) (by decide)
  have eq := price reached (by decide)
  have u : Path D U := OrdinalBridge.reachable 37 (by decide)
  exact ⟨Graph.bounds.2.1.trans_lt ((mul_lt_mul_of_pos_left gt_omega p).trans_eq eq.symm),eq,
    (rank_lt_iff reached u).mpr (by decide +kernel),eq.trans_le (mul_le_mul_left l.le _),
    mul_lt_mul_of_pos_left gt_omega (p.trans l),
    Tower.times_omega_pow_omega globalWO (Ordinal.typein_lt_type _ fourth)⟩

theorem U_path : Path D (up U) := by
  rw [show up U = run op (cut 34) [2,0,0,0,0,1] by cbv]
  exact below_run (OrdinalBridge.reachable 34 (by decide)) _

theorem P_path : Path D (up P) := by
  rw [show up P = run op (cut 16) [2,0,0,0,0,1] by cbv]
  exact below_run (OrdinalBridge.reachable 16 (by decide)) _

theorem gap {X : Diagram} (p : Path D (up X)) (ne : X ≠ []) :
    R X < total ↔ R (up X) < total := by
  have q := p.trans ((Path.append (IBLP.Shift.extra X 0) _).trans (Path.append X _))
  have t := rank_pos (sound030.ofPath q) ne
  rw [price p ne]
  exact ⟨Tower.times_omega_pow_omega globalWO,fun h =>
    (Graph.over t).trans ((mul_lt_mul_of_pos_left gt_omega t).trans h)⟩

theorem windows : (R U < total ↔ R (up U) < total) ∧ (R P < total ↔ R (up P) < total) ∧
    R (cut 35) < R (up U) ∧ R (up U) < R (cut 34) ∧
    R (cut 17) < R (up P) ∧ R (up P) < R (cut 16) := by
  exact ⟨gap U_path (by decide),gap P_path (by decide),
    (rank_lt_iff (OrdinalBridge.reachable 35 (by decide)) U_path).mpr (by decide +kernel),
    (rank_lt_iff U_path (OrdinalBridge.reachable 34 (by decide))).mpr (by decide +kernel),
    (rank_lt_iff (OrdinalBridge.reachable 17 (by decide)) P_path).mpr (by decide +kernel),
    (rank_lt_iff P_path (OrdinalBridge.reachable 16 (by decide))).mpr (by decide +kernel)⟩

#print axioms bound
#print axioms windows
end R5Pos.TowerGraph
