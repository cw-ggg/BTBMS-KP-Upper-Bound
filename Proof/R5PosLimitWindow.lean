import R5PosLimitAddress
/-! 在第 34、16 格，第九行到达 gate 时只剩三种第十行。 -/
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
open R5Pos.IterGraph (front frontRow path1 Frame U_frame P_frame descend path_front)

def margin (X A : Diagram) := (∃ i ≤ 1, closedTop A ++ [frontRow i] <+: X) ∨
    (∃ j ≤ 2, gate A ++ [row j] <+: X ∧ (j = 2 → 10 < X.length))

theorem ten (a : A = U ∨ A = P) (p : Path D Y) (q : Path D X) (h : Frame A Y)
    (e : R X = total) (lo : R A < total) (hi : R X < R Y) : margin X A := by
  obtain ⟨_,band,l,_⟩ := inner a p h
  have g := (band.mp lo).trans_eq e.symm
  have u := l.trans g
  rw [←(ZetaGraph.literal a).1] at u
  obtain ⟨i,r,t,v⟩ := descend p q h.1 u.le hi
  by_cases m : i ≤ 1
  · exact .inl ⟨i,m,by rw [←(ZetaGraph.literal a).2 i r];exact t⟩
  have k := v.resolve_left (by omega)
  rw [show i-1=1 by omega] at k
  rw [←(frame a).2.1] at g
  obtain ⟨j,b,d,_⟩ := descend (path_front p h 1) q (frame a).1 g.le k
  refine .inr ⟨j,b,by rw [←(frame a).2.2 j b];exact d,?_⟩
  rintro rfl
  have len : (path1 (start A) 2).length = 10 := by
    rw [(frame a).2.1];rcases a with rfl|rfl <;> rfl
  exact lt_of_not_ge fun h0 => g.ne (congrArg R (d.eq_of_length_le (h0.trans_eq len.symm)))

theorem upper (q : Path D X) (e : R X = total) (lo : R U < total) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ 34 ∧ i ≠ 17 ∧ i ≠ 18 ∧ X.take 7 = cut i ∧
        (i=34 → margin X U) ∧ (i=16 → margin X P) := by
  obtain ⟨i,a,b,h,k,c,_⟩ := DeepGraph.upper q e lo
  obtain ⟨Y,⟨s,r,_⟩,_⟩ := Graph.table lo
  have g := inside_of_rank s (lo.trans_eq r.symm) (r.trans_lt R5NewClock.ordinary_strict)
  have t := TR.same_rank g.path q (r.trans e.symm)
  obtain rfl := t
  obtain ⟨l,u⟩ := (rank_index_iff g i a (by omega)).mp c
  refine ⟨i,a,b,h,k,c,?_,?_⟩
  · rintro rfl
    exact ten (.inl rfl) (OrdinalBridge.reachable 33 (by decide)) q U_frame e lo u
  rintro rfl
  have y : R P < R (cut 16) :=
    (rank_lt_iff (OrdinalBridge.reachable 19 (by decide)) (OrdinalBridge.reachable 16 (by decide))).mpr (by decide)
  exact ten (.inr rfl) (OrdinalBridge.reachable 15 (by decide)) q P_frame e
    (y.trans_le (l.trans_eq e)) u

theorem seven (q : Path D X) (e : R X = total) :
    (∃ i : ℕ, i ≤ 11 ∧ X.take 7 = Window.low i ∧ (i=11 → nested.take 8 <+: X)) ∨ X = U ∨
    (∃ i : ℕ, 1 ≤ i ∧ i ≤ 34 ∧ i ≠ 17 ∧ i ≠ 18 ∧ X.take 7 = cut i ∧
        (i=34 → margin X U) ∧ (i=16 → margin X P)) := by
  rcases lt_trichotomy total (R U) with a|a|a
  · obtain ⟨i,h,_,_,p,v⟩ := Window.below q e a
    exact .inl ⟨i,h,by rw [←Window.low_length i h];exact (List.prefix_iff_eq_take.mp p).symm,v⟩
  · exact .inr (.inl (TR.same_rank q Window.u_path (e.trans a)))
  exact .inr (.inr (upper q e a))


#print axioms seven
end R5Pos.LimitGraph
