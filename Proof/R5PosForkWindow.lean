import R5PosForkAddress
set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 25000000
noncomputable section
namespace R5Pos.ForkGraph
open IBLP IBLP.WF030 IBLP.Shift OrdinalBridge
open OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
open R5Pos.Graph (total)
open R5TRExtraComplete (globalWO)
open scoped Ordinal
open R5Pos.DiagGraph (fork literal)
open R5Pos.IterGraph (route)
open OrdinalBridge.TbmsLower.Beyond (gamma gamma_base)
variable {X A : Diagram}
open IterGraph (path1 front path_front Frame U_frame P_frame)

def span (A : Diagram) (i : ℕ) := path1 (op (front A) 2) i

theorem frame (a : A = U ∨ A = P) : span A 6 = roof A ∧ span A 7 = bridge A ∧
    ∀ i ≤ 6, fork A <+: span A i ∧ (span A i).length = 10 := by
  refine ⟨?_,?_,?_⟩
  · rw [roof_eq];rcases a with rfl|rfl <;> cbv
  · rw [bridge_eq];rcases a with rfl|rfl <;> cbv
  intro i h
  have l : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases a with rfl|rfl <;> rcases l with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact ⟨List.prefix_iff_eq_take.mpr (by cbv),by cbv⟩

def margin (X A : Diagram) := front A <+: X ∨
    ∃ i ≤ 6, span A i <+: X ∧ (i = 6 → 10 < X.length)

theorem tighten {Y : Diagram} (a : A = U ∨ A = P) (p : Path D Y) (h : Frame A Y) (q : Path D X)
    (e : R X = total) (u : VerticalGraph.margin X A) : margin X A := by
  rcases u with b|b
  · exact .inl b
  right
  have pf : Path D (front A) := path_front p h 0
  have r : Path D (span A 6) := below_run (pf.next 2 ((sound030.ofPath pf).always _)) _
  have l : R A < total := by
    have v := q.trans (Path.ofPrefix b)
    have g := VerticalGraph.price v (by rcases a with rfl|rfl <;> decide)
    exact ((gamma_base _).trans_eq g.symm).trans_le ((Star.down q (Path.ofPrefix b)).trans_eq e)
  have low : R (span A 6) < R X := by
    rw [(frame a).1] at r ⊢
    exact ((roof_gap r (by rcases a with rfl|rfl <;> decide)).mp l).trans_eq e.symm
  have hi : R X < R (front A) := by
    apply (rank_lt_iff q pf).mpr
    obtain ⟨Z,rfl⟩ := b
    rw [IterGraph.front,fork,keys,keys,List.append_assoc,List.map_append,List.map_append,List.map_append]
    generalize (closedTop A).map Line.key = s
    induction s with
    | nil =>
      apply List.cons_lt_cons_iff.mpr;left
      rcases a with rfl|rfl <;> decide
    | cons t s ih => exact List.cons_lt_cons_iff.mpr (.inr ⟨rfl,ih⟩)
  obtain ⟨i,k,g,_⟩ := IterGraph.descend pf q (j:=2) (List.prefix_refl _) low.le hi
  refine ⟨i,k,g,?_⟩
  rintro rfl
  apply lt_of_not_ge
  intro f
  have b0 : span A 6 = X := g.eq_of_length_le (f.trans_eq ((frame a).2.2 6 le_rfl).2.symm)
  exact low.ne (congrArg R b0)

theorem seven (q : Path D X) (e : R X = total) :
    (∃ i : ℕ, i ≤ 11 ∧ X.take 7 = Window.low i ∧ (i=11 → nested.take 8 <+: X) ∧
      R (roof nested) < R X) ∨ X = U ∨
    (∃ i : ℕ, 1 ≤ i ∧ i ≤ 34 ∧ i ≠ 17 ∧ i ≠ 18 ∧ X.take 7 = cut i ∧
        (i=34 → margin X U) ∧ (i=16 → margin X P)) := by
  rcases VerticalGraph.seven q e with ⟨i,h,t,f,_⟩|d|⟨i,h,l,t,u,r,w,z⟩
  · exact .inl ⟨i,h,t,f,(congrArg R literal_roof).symm.trans_lt (bounds.2.2.1.trans_eq e.symm)⟩
  · exact .inr (.inl d)
  refine .inr (.inr ⟨i,h,l,t,u,r,?_,?_⟩)
  · rintro rfl
    exact tighten (.inl rfl) (OrdinalBridge.reachable 33 (by decide)) U_frame q e (w rfl)
  rintro rfl
  exact tighten (.inr rfl) (OrdinalBridge.reachable 15 (by decide)) P_frame q e (z rfl)

#print axioms seven
end R5Pos.ForkGraph
