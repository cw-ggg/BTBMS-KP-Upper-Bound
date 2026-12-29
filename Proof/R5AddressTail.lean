import R5AddressSearch

/-! 在已知目标图为真前缀时，选取严格后继只用连续的 0 和连续的 1。 -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace R5Address
open IBLP IBLP.WF030 IBLP.Shift
variable {X Z : Diagram} {i : Ordinal.{0}} {j : ℕ} {w : List ℕ}

theorem short (s : Sound Z) (a : X <+: Z) (b : X.length < Z.length) (e : R X = i) :
    ¬gone i Z := (live s).mpr (e.symm.trans_lt (proper_lt s a (fun h => b.ne (congrArg List.length h))))

theorem drop (a : X <+: Z) (b : X.length < Z.length) : X <+: op Z 0 := by
  apply List.prefix_iff_eq_take.mpr
  rw [show op Z 0 = Z.dropLast by rfl,List.dropLast_eq_take,List.take_take,min_eq_left (by omega)]
  exact List.prefix_iff_eq_take.mp a

theorem drop_eq (a : X <+: Z) (b : Z.length = X.length+1) : op Z 0 = X := by
  apply ((drop a (by omega)).eq_of_length_le _).symm
  rw [show op Z 0 = Z.dropLast by rfl,List.length_dropLast,b];omega

theorem ones (s : Sound Z) (a : X <+: Z) (b : Z.length = X.length+1) (e : R X = i)
    (t : trace i Z w) : ∃ m, w = List.replicate m 1 := by
  induction w generalizing Z with
  | nil => exact ⟨0,rfl⟩
  | cons j w ih =>
    have z : gone i (op Z 0) := (graph _ (s.next _)).mpr (by rw [drop_eq a b,e])
    have p : 0 < (active Z).pivot := Nat.pos_of_ne_zero fun h => exclusive ⟨h,z⟩ t.1
    have c := (drop a (by omega)).trans (s.nested (by decide : 0 ≤ 1))
    have d := (one s p).trans b
    have h : j = 1 := by
      have l := le_of_not_gt fun v => short (s.next 1) c (by omega) e (t.1.2 1 v)
      have n : j ≠ 0 := fun u => t.1.1 (u.symm ▸ z)
      omega
    subst j
    obtain ⟨m,rfl⟩ := ih (s.next 1) c d t.2
    exact ⟨m+1,List.replicate_succ.symm⟩

theorem tail (s : Sound Z) (a : X <+: Z) (b : X.length < Z.length) (e : R X = i)
    (t : trace i Z w) : ∃ m, w = List.replicate (Z.length - (X.length + 1)) 0 ++ List.replicate m 1 := by
  induction w generalizing Z with
  | nil =>
    have h : stop i Z := t
    have u : (op Z 0).length = Z.length-1 := List.length_dropLast
    have f : Z.length ≤ X.length+1 := le_of_not_gt fun k =>
      short (s.next 0) (drop a b) (by omega) e h.2
    exact ⟨0,by rw [Nat.sub_eq_zero_of_le f];rfl⟩
  | cons j w ih =>
    by_cases d : Z.length = X.length + 1
    · rw [d,Nat.sub_self,List.replicate_zero];exact ones s a d e t
    have u : (op Z 0).length = Z.length-1 := List.length_dropLast
    have f := short (s.next 0) (drop a b) (by omega) e
    have r : j = 0 := Nat.eq_zero_of_not_pos fun h => f (t.1.2 0 h)
    subst j
    obtain ⟨m,rfl⟩ := ih (s.next 0) (drop a b) (by omega) t.2
    refine ⟨m,?_⟩
    rw [show Z.length-(X.length+1) = (op Z 0).length-(X.length+1)+1 by omega,List.replicate_succ]
    rfl

def raise (X : Diagram) : Diagram := X ++ [⟨1,[0,X.length+1],[]⟩]

theorem final_row (p : Path D Z) (l : ¬gone i Z) (t : trace i Z w) (q : Path D X)
    (e : R X = i) : run op Z w = raise X := by
  have h := below_run p w
  have s := sound030.ofPath h
  have b : stop i (run op Z w) := by
    clear h s l p
    induction w generalizing Z with
    | nil => exact t
    | cons j w ih => exact ih t.2
  have r := finish (sound030.ofPath p) l t
  have c := TR.same_rank (h.next 0 (s.always _)) q (r.2.trans e.symm)
  have n : run op Z w ≠ [] := nonempty s ((live s).mpr ((Order.lt_succ _).trans_eq r.1.symm))
  have f := last_line s (clean h) (List.length_pos_iff.mpr n) b.1
  rw [active,List.getLast?_eq_some_getLast n,Option.getD_some] at f
  change (run op Z w).dropLast = X at c
  have u : (run op Z w).length = X.length+1 := by
    have y := congrArg List.length c
    rw [List.length_dropLast] at y
    have := List.length_pos_iff.mpr n;omega
  have z := List.dropLast_append_getLast n
  rw [f,u,c] at z
  exact z.symm

end R5Address
