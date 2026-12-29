import R5TriDepthShortest

/-! 原版图的相邻子项。下标 1 与 2 可以重合，其余相邻项严格增宽。 -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace R5Address
open IBLP IBLP.WF030 IBLP.Shift
variable {X Y : Diagram} {i j : ℕ}

private theorem longer (A : Diagram) (b : Book) (U V : Diagram) :
    (scan U.length A b U).length + V.length ≤ (scan (U++V).length A b (U++V)).length := by
  suffices aux : ∀ n, ∀ U V : Diagram, U.length=n → ∀ A b,
      (scan U.length A b U).length + V.length ≤ (scan (U++V).length A b (U++V)).length from
    aux _ U V rfl A b
  intro n
  induction n with
  | zero =>
    intro U V e A b
    rw [List.eq_nil_of_length_eq_zero e,List.nil_append,List.length_nil,scan]
    exact scanSize _ _ _
  | succ n ih =>
    intro U V e A b
    cases U with
    | nil => contradiction
    | cons r t =>
      have len : t.length=n := Nat.succ.inj e
      rw [List.cons_append,List.length_cons,List.length_cons,scan,scan]
      split
      · exact ih t V len _ _
      rw [List.map_append]
      have step (f : Line → Line) (D : Diagram) (w : Book) :
          (scan t.length D w (t.map f)).length + V.length ≤
          (scan (t++V).length D w (t.map f++V.map f)).length := by
        simpa only [List.length_append,List.length_map] using
          ih (t.map f) (V.map f) (by simp [len]) D w
      exact step _ _ _

theorem one (s : Sound X) (p : 0 < (active X).pivot) : (op X 1).length = X.length := by
  have r := s.ready p
  have a := r.sizeExpand (s.rows.top (by have := r.2.1;omega)) 1
  rw [op,if_neg (by omega),if_pos rfl,List.length_take,min_eq_left (by omega)]

theorem full (s : Sound X) (p : 0 < (active X).pivot) (n : ℕ) :
    (op X (n+2)).length < (op X (n+3)).length := by
  have r := s.ready p
  have a := s.rows.top (by have := r.2.1;omega)
  obtain ⟨t,e⟩ := (r.every a (n+1)).1.start
  let v := replacement (copies X (n+1))::t
  have l := r.longer a (n+1)
  have d : (copies X (n+2)).dropLast.drop (X.length-1) =
      (copies X (n+1)).dropLast.drop (X.length-1) ++ v := by
    rw [copies,e,List.drop_append_of_le_length (by rw [List.length_dropLast];omega)]
  rw [r.opExpand n,r.opExpand (n+1)]
  unfold expand
  rw [d]
  exact (Nat.lt_add_of_pos_right (by unfold v;simp)).trans_le (longer _ _ _ v)

/-- 最小的严格增宽下标。 -/
def advance (X : Diagram) (k : ℕ) : ℕ :=
  if k = 1 ∧ op X 1 = op X 2 then 3 else k+1

theorem next_width (s : Sound X) (p : 0 < (active X).pivot) (k : ℕ) :
    k < advance X k ∧ op X (advance X k-1) = op X k ∧
    (op X k).length < (op X (advance X k)).length := by
  unfold advance
  split
  · rename_i h
    obtain ⟨rfl,e⟩ := h
    rw [e]
    exact ⟨by decide,rfl,full s p 0⟩
  next h =>
    refine ⟨by omega,rfl,?_⟩
    match k with
    | 0 =>
      rw [one s p,show op X 0=X.dropLast by rfl,List.length_dropLast]
      have := (s.ready p).2.1;omega
    | 1 =>
      exact lt_of_not_ge fun d => h ⟨rfl,(s.nested (by decide : 1 ≤ 2)).eq_of_length_le d⟩
    | n+2 => exact full s p n

theorem follows (s : Sound X) (p : 0 < (active X).pivot) (k : ℕ) :
    R (op X k) < R (op X (advance X k)) ∧
    ∀ j, j < advance X k → R (op X j) ≤ R (op X k) := by
  obtain ⟨l,b,w⟩ := next_width s p k
  refine ⟨proper_lt (s.next _) (s.nested l.le) (fun e => w.ne (congrArg List.length e)),?_⟩
  intro j h
  have q := s.nested (by omega : j ≤ advance X k - 1)
  rw [b] at q
  rcases eq_or_ne (op X j) (op X k) with e|ne
  · exact (congrArg R e).le
  exact (proper_lt (s.next _) q ne).le

end R5Address
