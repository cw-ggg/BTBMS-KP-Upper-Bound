import R5TriDepthLimit
import ZThree.Equality

/-! 原版 0303 经两次删尾再走十六个 1，得到 0302 的严格后继。 -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
noncomputable section
namespace R5TriDepth
open IBLP IBLP.WF030 IBLP.Shift
open R5AdmissibleDomain R5TRExtraComplete
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.Fragments

abbrev Q := TR.seed 0
abbrev H := TR.seed 1
abbrev plus := TR.Z 0 16

theorem literal : fromLimit 0 ([3,0,3,0,0] ++ List.replicate 16 1) = plus ∧
    plus = Q ++ [TR.link 0 8] ∧ op plus 0 = Q := by
  refine ⟨TR.Z_entry 0 16,?_,?_⟩
  · cbv
  · cbv

theorem adjacent : R plus = Order.succ (R Q) ∧ R plus < R H := by
  refine ⟨?_,TR.Z_upper _ _⟩
  have s := sound030.ofPath (TR.Z_path 0 16)
  change Sound plus at s
  rw [literal.2.1] at s ⊢
  rw [succ_eq s (by simp) (by simp [active];rfl),List.dropLast_concat]

theorem zeros : run op H [0,0,0] = Q := by cbv

theorem first_three {i : ℕ} (h : ¬gone i Q) (u : List ℕ) :
    trace i H ([0,0,0] ++ u) ↔ trace i Q u := by
  have s := sound030.ofPath (TR.seed_path 1)
  have pull {X : Diagram} (a : Sound X) (b : ¬gone i (op X 0)) : ¬gone i X := by
    have v := (live (a.next _)).mp b
    have ne : X ≠ [] := by
      intro e
      rw [e,show op [] 0 = [] by rfl,rank_empty] at v
      exact (not_lt_of_ge bot_le) v
    exact (live a).mpr (v.trans (step_lt a ⟨ne,0,rfl⟩))
  rw [←zeros] at h ⊢
  have c : ¬gone i (op (op (op H 0) 0) 0) := h
  have b := pull ((s.next 0).next 0) c
  have a := pull (s.next 0) b
  exact ⟨fun r => r.2.2.2,fun r => ⟨⟨a,by simp⟩,⟨b,by simp⟩,⟨c,by simp⟩,r⟩⟩

theorem tests :
    (¬gone topCode plus ↔ sizeS ≤ size convention (Tagged.T 1)) ∧
    (¬gone topCode Q ↔ sizeS < size convention (Tagged.T 1)) ∧
    (¬gone cutCode plus ↔ total ≤ R Q) ∧ (¬gone cutCode Q ↔ total < R Q) := by
  have a : Sound plus := sound030.ofPath (TR.Z_path 0 16)
  have b : Sound Q := sound030.ofPath (TR.seed_path 0)
  rw [live a,live b,live a,live b,top_time,cut_time,adjacent.1,Order.lt_succ_iff,
    Order.lt_succ_iff,show size convention (Tagged.T 1) = R Q from (Joint.pi2_ca 0).2]
  exact ⟨Iff.rfl,Iff.rfl,Iff.rfl,Iff.rfl⟩

/-- 对任一行号给出同一真实根下的严格内点。 -/
theorem interior {i : ℕ} (h : ¬gone i Q) :
    ∃! u, trace i Q u ∧ trace i H ([0,0,0] ++ u) ∧ u ≠ [] ∧
      R (run op Q u) = Order.succ (time i) ∧ R (run op Q u) < R Q ∧
      R (op (run op Q u) 0) = time i := by
  have s : Sound Q := sound030.ofPath (TR.seed_path 0)
  obtain ⟨u,t,k⟩ := finite s h
  obtain ⟨a,b⟩ := finish s h t
  have z : 0 < (active Q).pivot := by cbv
  have l : Order.succ (time i) < R Q := by
    have j := (live s).mp h
    rw [expand_lim s z,Ordinal.lt_iSup_iff] at j
    obtain ⟨n,e⟩ := j
    exact (Order.succ_le_of_lt e).trans_lt (step_lt s ⟨nonempty s h,n+2,rfl⟩)
  exact ⟨u,⟨t,(first_three h u).mpr t,fun g => (a.trans_lt l).ne (by rw [g];rfl),
    a,a.trans_lt l,b⟩,fun _ v => k _ v.1⟩

theorem joint (paper : sizeS < size convention (Tagged.T 1)) :
    ∃ u v, trace cutCode Q u ∧ trace topCode Q v ∧
    R (run op Q u) = Order.succ total ∧ R (run op Q v) = Order.succ sizeS ∧
    R (run op Q u) ≤ R (run op Q v) ∧ R (run op Q v) < R Q ∧
    Path (run op Q v) (run op Q u) ∧
    R (op (run op Q u) 0) = total ∧ R (op (run op Q v) 0) = sizeS ∧
    (u = v ↔ total = sizeS) := by
  have a := tests.2.1.mpr paper
  have b := tests.2.2.2.mpr (perSeed.bound.trans_lt
    (paper.trans_eq (Joint.pi2_ca 0).2))
  obtain ⟨u,⟨tu,_,_,eu,_,bu⟩,_⟩ := interior b
  obtain ⟨v,⟨tv,_,_,ev,hv,bv⟩,_⟩ := interior a
  rw [cut_time] at eu bu
  rw [top_time] at ev bv
  have l := eu.trans_le ((Order.succ_le_succ perSeed.bound).trans_eq ev.symm)
  refine ⟨u,v,tu,tv,eu,ev,l,hv,TR.order_path (below_run (TR.seed_path _) _)
    (below_run (TR.seed_path _) _) l,bu,bv,?_,?_⟩
  · rintro rfl
    exact bu.symm.trans bv
  intro e
  rw [root_test.mpr e] at tu
  exact unique tu tv

end R5TriDepth
