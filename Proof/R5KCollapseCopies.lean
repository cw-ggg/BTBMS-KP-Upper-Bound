import R5KCollapseExpand

/-! Decode every complete native block, including arbitrary many helpers. -/
set_option autoImplicit false
namespace R5KCollapse
open BTBMS QB QB.History QB.History.Phys Price
variable {c j i n : ℕ} {T U : Tape} {A V L : Line}

theorem Left.cols (h : Left T U n) : tapeCols U n = tapeCols T n := by
  apply List.map_congr_left
  intro i hi
  rw [h _ (List.mem_range.mp hi)]

theorem tape_add (U : Tape) (j d : ℕ) : tapeCols U (j+d) = tapeCols U j ++
    (List.range d).map (fun i => printLine (j+i) (U (j+i))) := by
  simp [tapeCols,List.range_add,Function.comp_def]

theorem tape_cut (U : Tape) (h : c ≤ j) :
    (tapeCols U j).drop c = (List.range (j-c)).map (fun i => printLine (c+i) (U (c+i))) := by
  conv_lhs => rw [← Nat.add_sub_of_le h, tape_add]
  have e : (tapeCols U c).length = c := tape_length
  rw [List.drop_append_of_le_length e.ge,List.drop_eq_nil_of_le e.le,List.nil_append]

theorem extend_block (h : Copies T U j c n L) (lt : c < j) :
    ∃ W, Copies T W j c (n+1) L ∧ Left U W (j+n*(j-c)) := by
  let k := j+n*(j-c)
  let W : Tape := fun i => if i < k then U i else if i = k then L.map (moved c (n*(j-c))) else
    (T (i-(n+1)*(j-c))).map (moved c ((n+1)*(j-c)))
  have left : Left U W k := fun i hi => by simp [W,hi]
  refine ⟨W,⟨fun i hi => (left _ (show i < k by unfold k; omega)).trans (h.1 _ hi),?_⟩,left⟩
  intro m hm
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with l|rfl
  · obtain ⟨x,y⟩ := h.2 _ l
    have p := Nat.mul_lt_mul_of_pos_right l (show 0 < j-c by omega)
    have q := Nat.mul_le_mul_right (j-c) (show m+1 ≤ n from l)
    exact ⟨(left _ (by dsimp [k]; omega)).trans x,
      fun i a b => (left _ (by dsimp [k]; omega)).trans (y i a b)⟩
  · refine ⟨by simp [W,k],?_⟩
    intro i a b
    have e : k < i+(m+1)*(j-c) := by dsimp [k]; rw [Nat.succ_mul]; omega
    simp [W,not_lt.mpr e.le,e.ne']

theorem copies_print (r : Copies T U j c (n+1) (A ++ V)) (lt : c < j)
    (h : ∀ e ∈ V, e.1 < c ∧ FitsAt c e.2) :
    tapeCols U (j+(n+1)*(j-c)) = tapeCols U (j+n*(j-c)) ++
      (blockStep T j c A V (n+1) .empty).cols := by
  obtain ⟨e,w⟩ := r.2 n (Nat.lt_succ_self n)
  let k := j+n*(j-c)
  have eq : j+(n+1)*(j-c) = (k+1)+(j-(c+1)) := by dsimp [k]; rw [Nat.succ_mul]; omega
  rw [eq,tape_add,show tapeCols U (k+1) = tapeCols U k ++ [printLine k (U k)] by
    simp [tapeCols,List.range_succ],List.append_assoc,List.singleton_append,block_first lt h,
    tape_cut T (show c+1 ≤ j from lt),List.map_map]
  change _ ++ printLine k (U (j+n*(j-c))) :: _ = _
  rw [e]
  congr 2
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  have eq' : k+1+i = (c+1+i)+(n+1)*(j-c) := by dsimp [k]; rw [Nat.succ_mul]; omega
  rw [eq',w _ (by omega) (by omega)]
  exact (shift_line (by omega) _ _).symm

theorem iter_copies (lt : c < j) (h : ∀ e ∈ V, e.1 < c ∧ FitsAt c e.2) (n : ℕ) :
    ∃ U, Copies T U j c n (A ++ V) ∧ tapeCols U (j+n*(j-c)) = tapeCols T j ++
      (iterDown (blockStep T j c A V) n .empty).cols := by
  induction n with
  | zero => exact ⟨T,⟨fun _ _ => rfl,by simp⟩,by simp [iterDown,Tree.empty,Tree.cols]⟩
  | succ n ih =>
    obtain ⟨S,r,t⟩ := ih
    obtain ⟨U,u,l⟩ := extend_block r lt
    exact ⟨U,u,by rw [copies_print u lt h,l.cols,t,block_append,List.append_assoc]⟩

theorem expand_copies (lt : c < j) (g : Good T j) (q : ∀ e ∈ A, FitsAt j e.2) (n : ℕ) :
    ∃ U, Copies T U j c n (A ++ unused (T c) A) ∧
      expand (.node (tapeCols T j ++ [control (printLine j A) c])) n =
        some (forest U (j+n*(j-c))) := by
  have h := (g c lt).early
  obtain ⟨U,u,k⟩ := iter_copies (T := T) (A := A) (V := unused (T c) A) lt
    (fun _ e => h _ (List.mem_of_mem_drop e)) n
  have hc : c < (tapeCols T j).length := by rwa [tape_length]
  refine ⟨_,u,?_⟩
  rw [outer_raw hc n,forest,k,tape_length,List.getD_eq_getElem?_getD,tape_get lt,
    Option.getD_some,scan_eq (fun e he => (h e he).2) q]
  rfl

end R5KCollapse
