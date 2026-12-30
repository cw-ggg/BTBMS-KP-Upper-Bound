import R5PosRows
import R5TriDepthShortest

/-! 普通全型的稳定最短地址不会引入第二个零枢轴。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace R5Pos.Graph
open IBLP IBLP.WF030 IBLP.Shift
open R5TriDepth (common turn early_iff common_bound longest limit_word maximal reached)
variable {X : Diagram} {n : ℕ} {u : List ℕ}

theorem live_D : Live D := by
  intro j l h
  change j ≤ 6 at h
  rcases (show j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 by omega) with rfl|rfl|rfl|rfl|rfl <;> decide

theorem turns (p : Path D X) (h : total ≤ R X) (t : turn X n) (nz : n ≠ 0) :
    0 < (active X).pivot ∧ HighRow (active X) := by
  have s := sound030.ofPath p
  have b : R (op X 0) < total := (early_iff (s.next _)).mp (t.2 0 (Nat.pos_of_ne_zero nz))
  have low : R X.dropLast < total := by rwa [IBLP.zero] at b
  have pos : 0 < (active X).pivot := by
    by_contra! a
    have e : op X n = op X 0 := by rw [IBLP.zero,op,if_pos (.inr (by omega))]
    exact t.1 ((early_iff (s.next _)).mpr (e.symm ▸ b))
  refine ⟨pos,?_⟩
  by_contra u
  have a := (bare_of s pos).room
  have l : 0 < X.length := by omega
  have k := clean p X.length l le_rfl
  have i := s.indexed _ l le_rfl
  rw [activeLine] at k i
  have src : Source (active X) X.length := ⟨s.rows.top l,i.window,k.1⟩
  have c : (active X).count = 1 := by
    have := src.sh.posCount
    have e : ¬2 ≤ (active X).count := fun f => u (.inl f)
    omega
  have e : (active X).minPt = 1 := by
    have d : ¬1 < (active X).minPt := fun f => u (.inr f)
    rw [Line.pivot,c] at pos
    change 0 < (active X).minPt at pos;omega
  have f : X = IBLP.Shift.extra X.dropLast 0 := by
    have r := pair_of src c
    rw [e] at r
    rw [IBLP.Shift.extra,List.length_dropLast,show X.length-1+1=X.length by omega,if_pos rfl]
    change X = X.dropLast ++ [two 1 X.length]
    rw [←r,active,List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos l),Option.getD_some,
      List.dropLast_append_getLast]
  have nd : X.dropLast ≠ [] := List.ne_nil_of_length_pos (by rw [List.length_dropLast];omega)
  have q : Path D (IBLP.Shift.extra X.dropLast 0) := by rwa [←f]
  exact h.not_gt ((congrArg R f).trans_lt ((separation q nd).mp low))

theorem stable_rows (p : Path D X) (h : total ≤ R X) (g : Live X) (t : common X u) :
    Live (run op X u) := by
  induction u generalizing X with
  | nil => exact g
  | cons n u ih =>
    have s := sound030.ofPath p
    have a : total ≤ R (op X n) := not_lt.mp fun l => t.1.1 ((early_iff (s.next _)).mpr l)
    apply ih (p.next n (s.always n)) a _ t.2
    by_cases z : n = 0
    · rw [z,IBLP.zero];exact g.initial (List.dropLast_prefix _)
    obtain ⟨v,w⟩ := turns p h t.1 z
    exact live_step p g w v n

theorem prefix_filter (p : Path D X) (e : R X = total) : Live X ∧ HighRow (active X) := by
  have b : total ≤ R D := e.ge.trans (Star.down (.here D) p)
  obtain ⟨u,f,_⟩ := limit_word (.here D) b
  have a := (maximal (.here D) b).mp f
  have d := ((reached (.here D) b).mp a).2
  have v : X = run op D u := TR.same_rank p (below_run (.here D) u) (e.trans d.symm)
  exact ⟨by rw [v];exact stable_rows (.here D) b live_D a.1,high p e⟩

#print axioms prefix_filter
end R5Pos.Graph
