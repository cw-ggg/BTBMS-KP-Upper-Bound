import R5PosDiagRoute
set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 25000000
noncomputable section
namespace R5Pos.VerticalGraph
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
open R5Pos.DiagGraph (fork)

theorem no_gate (p : Path D (fork A)) (ne : A ≠ []) (q : Path D X) (e : R X = total) :
    ¬ gate A <+: X := by
  intro h
  have l : R A < total := by
    have r := q.trans (Path.ofPrefix h)
    have s : R A < R (gate A) := by rw [ZetaGraph.rank r ne];exact Zeta.above _
    exact s.trans_le ((Star.down q (Path.ofPrefix h)).trans_eq e)
  apply ((gap p ne).mp l).not_gt
  rw [←e]
  apply (rank_lt_iff q p).mpr
  obtain ⟨Z,rfl⟩ := h
  rw [gate_eq,fork,keys,keys,List.append_assoc,List.map_append,List.map_append,List.map_append]
  generalize (closedTop A).map Line.key = s
  induction s with
  | nil =>
    apply List.cons_lt_cons_iff.mpr;left
    change [A.length+3,A.length+2] < [A.length+3,A.length+2,0]
    simp
  | cons t l ih => exact List.cons_lt_cons_iff.mpr (.inr ⟨rfl,ih⟩)

theorem no_nested (q : Path D X) (e : R X = total) : ¬gate nested <+: X :=
  no_gate reached (by decide) q e

def margin (X A : Diagram) := front A <+: X ∨ fork A <+: X

theorem refine_upper (a : A = U ∨ A = P) (p : Path D Y) (h : Frame A Y) (q : Path D X)
    (e : R X = total) (u : LimitGraph.margin X A) : margin X A := by
  rcases u with ⟨i,t,b⟩|⟨_,_,t,_⟩
  · rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact .inl b
    exact .inr (by rw [show fork A = closedTop A ++ [frontRow 1] by rcases a with rfl|rfl <;> rfl];exact b)
  have f : Path D (fork A) := by
    rw [show fork A = path1 (front A) 1 by rcases a with rfl|rfl <;> cbv]
    exact path_front p h 1
  exact (no_gate f (by rcases a with rfl|rfl <;> decide) q e ((List.prefix_append ..).trans t)).elim

theorem seven (q : Path D X) (e : R X = total) :
    (∃ i : ℕ, i ≤ 11 ∧ X.take 7 = Window.low i ∧ (i=11 → nested.take 8 <+: X) ∧
      (¬ gate nested <+: X)) ∨ X = U ∨
    (∃ i : ℕ, 1 ≤ i ∧ i ≤ 34 ∧ i ≠ 17 ∧ i ≠ 18 ∧ X.take 7 = cut i ∧
        (i=34 → margin X U) ∧ (i=16 → margin X P)) := by
  rcases lt_trichotomy total (R U) with a|a|a
  · obtain ⟨i,h,_,_,p,v⟩ := Window.below q e a
    exact .inl ⟨i,h,by rw [←Window.low_length i h];exact (List.prefix_iff_eq_take.mp p).symm,v,no_nested q e⟩
  · exact .inr (.inl (TR.same_rank q Window.u_path (e.trans a)))
  obtain ⟨i,h,l,t,u,r,w,z⟩ := LimitGraph.upper q e a
  refine .inr (.inr ⟨i,h,l,t,u,r,?_,?_⟩)
  · rintro rfl
    exact refine_upper (.inl rfl) (OrdinalBridge.reachable 33 (by decide)) U_frame q e (w rfl)
  rintro rfl
  exact refine_upper (.inr rfl) (OrdinalBridge.reachable 15 (by decide)) P_frame q e (z rfl)

/-- 正下标稳定地址的出发图若在这类扩展内跨界，只有 γ 端点本身可行。 -/
theorem turn (q : Path D X) (hi : total ≤ R X) {n : ℕ} (t : R5TriDepth.turn X n)
    (pos : 0 < n) (p : Path D (fork A)) (ne : A ≠ []) (h : A <+: X.dropLast)
    (v : R X ≤ R (fork A)) : X = fork A ∧ R X = total := by
  have u : R (op X 0) < total := (R5TriDepth.early_iff ((sound030.ofPath q).next _)).mp (t.2 0 pos)
  have r := q.next 0 ((sound030.ofPath q).always _)
  rw [IBLP.zero] at u r
  have a := (gap p ne).mp ((Star.down r (Path.ofPrefix h)).trans_lt u)
  exact ⟨TR.same_rank q p (le_antisymm v (a.trans hi)),le_antisymm (v.trans a) hi⟩

#print axioms seven
#print axioms no_gate
#print axioms turn
end R5Pos.VerticalGraph
