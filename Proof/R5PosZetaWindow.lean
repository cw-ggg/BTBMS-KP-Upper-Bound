import R5PosZetaDecor
/-! 两个边格的第九行限制。 -/
set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 25000000
noncomputable section
namespace R5Pos.ZetaGraph
open IBLP IBLP.WF030 IBLP.Shift OrdinalBridge
open OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
open R5Pos.Graph (total)
open R5TRExtraComplete (globalWO)
open R5Pos.Iter (eps zetaAbove zetaLimit)
open IBLP.Shift.TR (latch series)
open scoped Ordinal
variable {X A Y : Diagram}
open R5Pos.IterGraph (front frontRow path1 Frame U_frame P_frame descend path_front ladder)

theorem literal (a : A = U ∨ A = P) : path1 (front A) 2 = gate A ∧
    ∀ i ≤ 2, path1 (front A) i = closedTop A ++ [frontRow i] := by
  constructor
  · rw [gate_eq];rcases a with rfl|rfl <;> cbv
  intro i h
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> rcases a with rfl|rfl <;> cbv

theorem inner (a : A = U ∨ A = P) (p : Path D Y) (h : Frame A Y) (ny : Y ≠ []) :
    Path D (gate A) ∧ (R A < total ↔ R (gate A) < total) ∧
    R (ladder A) < R (gate A) ∧ R (gate A) < R Y := by
  have ne : A ≠ [] := by rcases a with rfl|rfl <;> decide
  have g := path_front p h 2
  rw [(literal a).1] at g
  refine ⟨g,gap g ne,?_,?_⟩
  · have u := (IterGraph.bands p h ne ny).2.1
    rw [IterGraph.ladder_rank u ne,rank g ne];exact Zeta.improve _
  have r := p.next 2 ((sound030.ofPath p).always _)
  have f := Path.ofPrefix h.1
  have u : Path (front A) (path1 (front A) 2) := (sound030.ofPath (r.trans f)).paths.mp ⟨_,rfl⟩
  rw [←(literal a).1]
  exact (Star.down r (f.trans u)).trans_lt (step_lt (sound030.ofPath p) ⟨ny,2,rfl⟩)

theorem gaps : (R U < total ↔ R (gate U) < total) ∧ (R P < total ↔ R (gate P) < total) ∧
    R (ladder U) < R (gate U) ∧ R (gate U) < R (cut 33) ∧
    R (ladder P) < R (gate P) ∧ R (gate P) < R (cut 15) := by
  obtain ⟨_,u,t,b⟩ := inner (.inl rfl) (OrdinalBridge.reachable 33 (by decide)) U_frame (by decide)
  obtain ⟨_,v,r,d⟩ := inner (.inr rfl) (OrdinalBridge.reachable 15 (by decide)) P_frame (by decide)
  exact ⟨u,v,t,b,r,d⟩

def margin (X A : Diagram) := ∃ i ≤ 2, closedTop A ++ [frontRow i] <+: X ∧ (i = 2 → 9 < X.length)

theorem nine (a : A = U ∨ A = P) (p : Path D Y) (q : Path D X) (h : Frame A Y) (ny : Y ≠ [])
    (e : R X = total) (lo : R A < total) (hi : R X < R Y) : margin X A := by
  have l := ((inner a p h ny).2.1.mp lo).trans_eq e.symm
  rw [←(literal a).1] at l
  obtain ⟨i,u,t,_⟩ := descend p q h.1 l.le hi
  refine ⟨i,u,by rw [←(literal a).2 i u];exact t,?_⟩
  rintro rfl
  have len : (path1 (front A) 2).length = 9 := by
    rw [(literal a).1,gate_eq];rcases a with rfl|rfl <;> rfl
  exact lt_of_not_ge fun v => l.ne (congrArg R (t.eq_of_length_le (v.trans_eq len.symm)))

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
    exact nine (.inl rfl) (OrdinalBridge.reachable 33 (by decide)) q U_frame (by decide) e lo u
  rintro rfl
  have y : R P < R (cut 16) :=
    (rank_lt_iff (OrdinalBridge.reachable 19 (by decide)) (OrdinalBridge.reachable 16 (by decide))).mpr (by decide)
  exact nine (.inr rfl) (OrdinalBridge.reachable 15 (by decide)) q P_frame (by decide) e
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


#print axioms gaps
#print axioms seven
end R5Pos.ZetaGraph
