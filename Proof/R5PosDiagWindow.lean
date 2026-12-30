import R5PosDiagAddress
set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 25000000
noncomputable section
namespace R5Pos.DiagGraph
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
open R5Pos.IterGraph (front frontRow path1 Frame U_frame P_frame path_front)

def margin (X A : Diagram) := (∃ i ≤ 1, closedTop A ++ [frontRow i] <+: X) ∨ branch X A

theorem refine_upper (a : A = U ∨ A = P) (p : Path D Y) (h : Frame A Y) (q : Path D X)
    (e : R X = total) (lo : R A < total) (u : LimitGraph.margin X A) : margin X A := by
  rcases u with t|⟨j,_,t,_⟩
  · exact .inl t
  have f : Path D (fork A) := by
    rw [show fork A = path1 (front A) 1 by rcases a with rfl|rfl <;> cbv]
    exact path_front p h 1
  have z : Frame3 A := a.imp_right Or.inl
  exact .inr (between z f q e lo (before z q f ((List.prefix_append ..).trans t)))

theorem lower (q : Path D X) (e : R X = total) :
    (gate nested <+: X ↔ total < R (fork nested)) ∧ (gate nested <+: X → branch X nested) := by
  have f : Path D (fork nested) := by rw [←literal];exact R5TriLower.via _
  have z : Frame3 nested := .inr (.inr rfl)
  have l := (Diag.above _).trans (low.2.1.symm.trans_lt low.2.2.1)
  have b := fun h => between z f q e l (e.trans_lt h)
  have u := fun h => e.symm.trans_lt (before z q f h)
  refine ⟨⟨u,fun h => ?_⟩,fun h => b (u h)⟩
  rcases b h with t|⟨t,_⟩
  · exact (List.prefix_append ..).trans t
  rw [diag_eq] at t
  exact (List.prefix_append ..).trans t

theorem seven (q : Path D X) (e : R X = total) :
    (∃ i : ℕ, i ≤ 11 ∧ X.take 7 = Window.low i ∧ (i=11 → nested.take 8 <+: X) ∧
      (gate nested <+: X → branch X nested)) ∨ X = U ∨
    (∃ i : ℕ, 1 ≤ i ∧ i ≤ 34 ∧ i ≠ 17 ∧ i ≠ 18 ∧ X.take 7 = cut i ∧
        (i=34 → margin X U) ∧ (i=16 → margin X P)) := by
  rcases lt_trichotomy total (R U) with a|a|a
  · obtain ⟨i,h,_,_,p,v⟩ := Window.below q e a
    exact .inl ⟨i,h,by rw [←Window.low_length i h];exact (List.prefix_iff_eq_take.mp p).symm,v,(lower q e).2⟩
  · exact .inr (.inl (TR.same_rank q Window.u_path (e.trans a)))
  obtain ⟨i,h,l,t,u,r,w,z⟩ := LimitGraph.upper q e a
  refine .inr (.inr ⟨i,h,l,t,u,r,?_,?_⟩)
  · rintro rfl
    exact refine_upper (.inl rfl) (OrdinalBridge.reachable 33 (by decide)) U_frame q e a (w rfl)
  rintro rfl
  have y : R P < R (cut 16) :=
    (rank_lt_iff (OrdinalBridge.reachable 19 (by decide)) (OrdinalBridge.reachable 16 (by decide))).mpr (by decide)
  have v := (Star.down q (Path.ofPrefix (List.take_prefix 7 X))).trans_eq e
  rw [r] at v
  exact refine_upper (.inr rfl) (OrdinalBridge.reachable 15 (by decide)) P_frame q e (y.trans_le v) (z rfl)

#print axioms seven
end R5Pos.DiagGraph
