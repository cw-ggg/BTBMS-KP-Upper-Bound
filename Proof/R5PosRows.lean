import R5PosGraph

/-! 正枢轴在原版复制和补全中的传递。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Pos.Graph
open IBLP IBLP.WF030 IBLP.Shift
variable {X Y U : Diagram} {r : Line} {n j m : ℕ} {b : Book}

def Live (X : Diagram) := ∀ j, 1 < j → j ≤ X.length → 0 < (line X j).pivot
def Positive (X : Diagram) := ∀ r ∈ X, 0 < r.pivot

theorem Live.initial (h : Live X) (p : Y <+: X) : Live Y := by
  intro i l u
  rw [←lineInitial p u (by omega)]
  exact h _ l (Nat.le_trans u p.length_le)

theorem Live.more (h : Live X) (v : Positive Y) : Live (X++Y) := by
  intro j l t
  by_cases a : j ≤ X.length
  · rw [lineInitial (List.prefix_append _ _) a (by omega)];exact h j l a
  rw [List.length_append] at t
  rw [line,List.getElem?_append_right (by omega),List.getElem?_eq_getElem (by omega),Option.getD_some]
  exact v _ (List.getElem_mem _)

theorem move_pos (f : Frame X) (v : HighRow (active X)) (a : ℕ)
    (c : CanSend (active X) a) (p : 0 < a ∨ (active X).pivot = 1) :
    0 < (active X).ap X.length a := by
  have s := f.ctrl
  rw [Line.ap];split
  · rename_i l
    rcases p with h|h
    · exact h
    have e := s.minimum
    have q := v.resolve_right (by omega)
    have u := (min_zero s h q).2
    omega
  split
  · have := f.ready.1;omega
  rename_i t u
  have e := s.oldLoc (List.mem_of_mem_take (c (by omega) (by omega))) (by omega)
  have h := s.strictly (j:=0) (k:=(active X).pts.idxOf a + (active X).period)
    (by have := s.pos;omega) (by have := s.sum;omega)
  exact Nat.zero_le _ |>.trans_lt h

theorem live_copy (f : Frame X) (g : Live X) (v : HighRow (active X)) : Live (copy X) := by
  apply Live.more (g.initial (List.dropLast_prefix _))
  intro _ a
  obtain ⟨r,z,rfl⟩ := List.mem_map.mp a
  obtain ⟨i,l,t,rfl⟩ := rawMem z
  have m : Mapped ((active X).ap X.length) (line X i) (transfer X (active X) (line X i)) := ⟨rfl,rfl⟩
  have s := f.rows i (by omega) t
  rw [m.pivot s]
  have u := f.ready.1
  apply move_pos f v
  · apply f.ready.2.2 _ z
    rw [Line.pivot,Line.idx _ (by have := s.within;omega)]
    exact List.getElem_mem _
  by_cases h : 1 < i
  · exact .inl (g _ h t)
  exact .inr (by omega)

theorem live_all (f : Frame X) (g : Live X) (v : HighRow (active X)) (n : ℕ) :
    Live (IBLP.copies X n) ∧ HighRow (active (IBLP.copies X n)) := by
  induction n with
  | zero => exact ⟨g,v⟩
  | succ n ih =>
    refine ⟨live_copy (f.each n) ih.1 ih.2,?_⟩
    have c := (f.each n).ctrl
    have a : 1 < (active (IBLP.copies X (n+1))).pivot := by
      rw [IBLP.copies,(f.each n).ready.nextPivot c]
      have := (f.each n).ready.1
      have := (f.each n).room
      omega
    by_cases h : 2 ≤ (active (IBLP.copies X (n+1))).count
    · exact .inl h
    have b : (active (IBLP.copies X (n+1))).count = 1 := by have := (f.each (n+1)).ctrl.posCount; omega
    rw [Line.pivot,b] at a;exact .inr a

theorem live_src (f : Frame X) (g : Live X) (v : HighRow (active X)) (n : ℕ) :
    Positive ((IBLP.copies X n).dropLast.drop (X.length-1)) := by
  intro r a
  obtain ⟨i,l,t,rfl⟩ := rawMem a
  have := f.room
  have := f.ready.1
  exact (live_all f g v n).1.initial (List.dropLast_prefix _) _ (by omega) t

theorem live_group (a : Source r (X.length+1)) (v : 0 < r.pivot)
    (s : Sound (X++family (X.length+1) (markCompletion X b r)
       (gap X (markCompletion X b r)))) :
    Positive (family (X.length+1) (markCompletion X b r) (gap X (markCompletion X b r))) := by
  by_cases c : 2 ≤ r.count
  · intro z m
    have k := wide_group a c s _ m
    obtain ⟨i,h,d⟩ := List.mem_iff_getElem.mp m
    have u := s.rows (X.length+i+1) (by omega) (by rw [List.length_append];omega)
    rw [show X.length+i+1=X.length+1+i by omega,lineApp X _ rfl i,List.getElem?_eq_getElem h,Option.getD_some,d] at u
    have l := u.strictly (j:=0) (k:=z.count-1) (by omega) (by have := u.within;omega)
    exact Nat.zero_le _ |>.trans_lt l
  have d := a.kind.2 (by have := a.sh.posCount;omega)
  have e : markCompletion X b r = r := by rw [markCompletion,a.nostar (by omega)];rfl
  rw [e,show gap X r = [] by simp [IBLP.gap,d]]
  intro z h
  change z ∈ [r] at h
  exact (List.mem_singleton.mp h).symm ▸ v

theorem live_rem (a : Suffix m (r::U)) (v : Positive (r::U)) (n : ℕ) (T : List ℕ) :
    Positive (remainder n T U) := by
  unfold remainder
  split
  · exact fun t h => v t (List.mem_cons_of_mem _ h)
  intro t h
  obtain ⟨q,w,rfl⟩ := List.mem_map.mp h
  have f : Mapped (fun i => if n < i then i+T.length else i) q (raiseAfter n T.length q) := ⟨rfl,rfl⟩
  obtain ⟨i,l,d,rfl⟩ := rawMem (n:=0) (X:=U) (by simpa using w)
  have e := a (i+1) (by omega) (by simp;omega)
  have j := v _ (List.mem_cons_of_mem r w)
  have u : line (r::U) (i+1) = line U i := by cases i <;> first | omega | rfl
  rw [u] at e
  rw [f.pivot e.sh];split <;> omega

theorem live_scan (h : Live X) (u : Suffix X.length U) (v : Positive U)
    (s : Sound (scan n X b U)) : Live (scan n X b U) := by
  induction n generalizing X b U with
  | zero => exact h
  | succ n ih =>
    cases U with
    | nil => exact h
    | cons r t =>
      rw [step_scan] at s ⊢
      exact ih (h.more (live_group u.hd (v _ (by simp)) (s.prefix (scanPrior ..)))) u.step
        (live_rem u v _ _) s

theorem live_step (p : Path D X) (g : Live X) (v : HighRow (active X))
    (h : 0 < (active X).pivot) (n : ℕ) : Live (op X n) := by
  have s := sound030.ofPath p
  have d (i : ℕ) : Live (expand X (i+1)) := live_scan (g.initial (List.dropLast_prefix _))
    (originals s (clean p).kinds h _) (live_src (bare_of s h).toFrame g v _) (expand_sound s h _)
  match n with
  | 0 => rw [IBLP.zero];exact g.initial (List.dropLast_prefix _)
  | 1 => rw [op,if_neg (by omega),if_pos rfl];exact (d 0).initial (List.take_prefix _ _)
  | i+2 => rw [expand_op h];exact d i
end R5Pos.Graph
