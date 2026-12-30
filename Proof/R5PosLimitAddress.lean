import R5PosLimitGraph
/-! 原版下界及两个边格中的区间。 -/
set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 25000000
noncomputable section
namespace R5Pos.LimitGraph
open IBLP IBLP.WF030 IBLP.Shift OrdinalBridge
open OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
open R5Pos.Graph (total)
open R5TRExtraComplete (globalWO)
open IBLP.Shift.TR (latch series mass)
open scoped Ordinal
open OrdinalBridge.TbmsLower (phi phi_normal)
open OrdinalBridge.TbmsLower.Beyond (Valid seat)
open R5Pos.ZetaGraph (gate gate_eq)
variable {X A Y : Diagram} {P₀ : List Diagram}
open R5Pos.IterGraph (route path1 front Frame U_frame P_frame path_front)

def digits := route ++ [2] ++ List.replicate 19 0 ++ [1,1]

theorem address : fromLimit 0 digits = square nested := by
  have h : fromLimit 0 route = closedTop nested ++ [⟨3,[0,1,20,21,22],[]⟩] := by cbv
  have r (s : List ℕ) : fromLimit 0 (route ++ s) = run op (fromLimit 0 route) s := by
    simp [fromLimit,run,List.foldl_append]
  rw [digits,List.append_assoc,List.append_assoc,r,h,square_eq,gate_eq];cbv

theorem low : R (gate nested) < R (square nested) ∧ R (square nested) = Limit.ceiling (R nested) ∧
    R (square nested) < total ∧ R (square nested) < R U := by
  have p : Path D (square nested) := by rw [←address];exact R5TriLower.via _
  have a := Graph.bounds
  have lo : R nested < total := a.1.trans (a.2.2.2.1.trans_lt a.2.2.2.2.2.1)
  refine ⟨?_,price p (by decide),(gap p (by decide)).mp lo,
    (rank_lt_iff p Window.u_path).mpr (by decide +kernel)⟩
  rw [square_eq] at p ⊢
  exact proper_lt (sound030.ofPath p) (List.prefix_append ..) (by simp)

def row : ℕ → Line
  | 0 => ⟨1,[8,9,10],[]⟩
  | 1 => ⟨1,[9,10],[]⟩
  | _ => ⟨1,[8,10],[]⟩

def start (A : Diagram) := gate A ++ [row 0]

theorem frame (a : A = U ∨ A = P) : start A <+: op (path1 (front A) 1) 2 ∧
    path1 (start A) 2 = square A ∧ ∀ i ≤ 2, path1 (start A) i = gate A ++ [row i] := by
  refine ⟨List.prefix_iff_eq_take.mpr ?_,?_,?_⟩
  · rcases a with rfl|rfl <;> cbv
  · rw [square_eq];rcases a with rfl|rfl <;> cbv
  intro i h
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> rcases a with rfl|rfl <;> cbv

theorem inner (a : A = U ∨ A = P) (p : Path D Y) (h : Frame A Y) :
    Path D (square A) ∧ (R A < total ↔ R (square A) < total) ∧
    R (gate A) < R (square A) ∧ R (square A) < R (path1 (front A) 1) := by
  have q := path_front p h 1
  have r := q.next 2 ((sound030.ofPath q).always _)
  have u := r.trans (Path.ofPrefix (frame a).1)
  have v := below_run u (List.replicate 2 1)
  change Path D (path1 (start A) 2) at v
  rw [(frame a).2.1] at v
  refine ⟨v,gap v (by rcases a with rfl|rfl <;> decide),?_,?_⟩
  · rw [square_eq] at v ⊢
    exact proper_lt (sound030.ofPath v) (List.prefix_append ..) (by simp)
  have s : Path (start A) (path1 (start A) 2) := (sound030.ofPath u).paths.mp ⟨_,rfl⟩
  rw [←(frame a).2.1]
  exact (Star.down r ((Path.ofPrefix (frame a).1).trans s)).trans_lt
    (step_lt (sound030.ofPath q) ⟨by rcases a with rfl|rfl <;> decide,2,rfl⟩)

#print axioms low
#print axioms inner
end R5Pos.LimitGraph
