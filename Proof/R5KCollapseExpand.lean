import R5KCollapseScan

/-! The outer, depth-zero branch of BTBMS.expand. -/
set_option autoImplicit false
namespace R5KCollapse
open BTBMS QB QB.History QB.History.Phys Price
variable {c j i n : ℕ} {T U : Tape} {A V : Line}
private theorem tail_cols (D : List Column) (K : Column) :
    tailLayerCols (D ++ [K]) = tailLayerCol K := by
  induction D with
  | nil => simp [tailLayerCols]
  | cons _ D ih => cases D <;> simp_all [tailLayerCols]

private theorem tail_col (T : Column) (y : Nat) (H : F) :
    tailLayerCol (T ++ [(y,H)]) = 1 + tailLayer H := by
  induction T with
  | nil => simp [tailLayerCol]
  | cons _ T ih => cases T <;> simp_all [tailLayerCol]

variable {D : List Column}
mutual
private theorem map_zero (H : F) : Tree.map (shiftVal 0 0) H = H := by
  cases H with | node D => rw [Tree.map,map_cols_zero]
private theorem map_cols_zero (D : List Column) : Tree.mapCols (shiftVal 0 0) D = D := by
  cases D with
  | nil => rfl
  | cons K D => rw [Tree.mapCols,map_col_zero,map_cols_zero]
private theorem map_col_zero (K : Column) : Tree.mapCol (shiftVal 0 0) K = K := by
  cases K with
  | nil => rfl
  | cons x T =>
    rcases x with ⟨p,H⟩
    rw [Tree.mapCol,map_zero,map_col_zero]; simp [shiftVal]
end
private theorem replace_last (r d : Nat) (Z : F) (K : Column) :
    replaceAt r d Z 0 (.node (D ++ [K])) =
      .node (D.map (Tree.mapCol (shiftVal r d)) ++ Z.cols) := by
  rw [replaceAt]
  rw [List.dropLast_concat]
  simp


theorem outer_raw (hc : c < D.length) (n : ℕ) (S : Column) :
    let H := D.getD c []
    let W := H.drop (rootAppendingStart H c (control S c) D.length)
    expand (.node (D ++ [control S c])) n = some (.node (D ++
      (iterDown (stage c (D.length-c) S W (D.drop (c+1))) n .empty).cols)) := by
  let E : Forest := .node (D ++ [control S c])
  have h : E.cols ≠ [] := by simp [E,Tree.cols]
  have tl : tailLayer E = 0 := by
    unfold E; rw [tailLayer,tail_cols,QB.History.Phys.control,tail_col]
    simp [Tree.empty,tailLayer,tailLayerCols]
  have ht : tailNum E 0 = D.length := by simp [E,tailNum,skipLayers,leftCount,Tree.cols]
  have hr : rootAt E 0 = c := by
    simp [rootAt,E,skipLayers,lastEntry?,Tree.cols,QB.History.Phys.control]
  have rl : rootLayer E c 0 = some (0,c) := by
    simp [rootLayer,rootLayerAux,E,Tree.cols,show c < D.length + 1 by omega]
  have hd : (D ++ [control S c]).getD c [] = D.getD c [] := by
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_left hc]
  have body : ∀ b Z D', ascendReplace c b (some ((↑(0:Nat) : Int)-↑(0:Nat))) Z
      (.node (D' ++ [control S c])) = .node (D'.map (Tree.mapCol (shiftVal c b)) ++ Z.cols) :=
    fun _ _ _ => replace_last _ _ _ _
  have z : Tree.mapCol (shiftVal 0 0) = id := funext map_col_zero
  dsimp only
  change expand E n = _
  rw [expand]
  simp only [tl, show (0 : Int).toNat = 0 by rfl]
  split
  · omega
  simp only [if_false,show isSpecial E 0 = false from rfl,Bool.false_eq_true]
  rw [hr,ht,rl]
  have hz : (control S c).dropLast = S := List.dropLast_concat
  simp only [lt_self_iff_false,if_false,skipLayers,E,Tree.cols,List.length_append,
    List.length_cons,List.length_nil,Nat.add_sub_cancel,bne_iff_ne,if_pos hc.ne,
    Nat.sub_self,hd,List.getLast?_concat,Option.getD_some,hz,
    List.drop_append_of_le_length (show c+1 ≤ D.length by omega),replace_last,body]
  rw [z,List.map_id]
  rfl

def tapeCols (T : Tape) (n : ℕ) := (List.range n).map fun i => printLine i (T i)
def forest (T : Tape) (n : ℕ) : Forest := .node (tapeCols T n)

@[simp] theorem tape_length : (tapeCols T n).length = n := by simp [tapeCols]
theorem tape_get (h : i < n) : (tapeCols T n)[i]? = some (printLine i (T i)) := by
  simp [tapeCols,List.getElem?_range h]

theorem forest_succ : forest T (j+1) = .node (tapeCols T j ++ [printLine j (T j)]) := by
  simp [forest,tapeCols,List.range_succ]

theorem shift_line (h : c ≤ i) (L : Line) (d : ℕ) :
    Tree.mapCol (shiftVal c d) (printLine i L) = printLine (i+d) (L.map (moved c d)) := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    simp only [printLine,List.map_cons,Tree.mapCol,outer_shift h d,show shift c d i = i+d by
      simp [shift,h]] at *
    rw [ih]; rfl

theorem shift_donor (h : ∀ e ∈ V, e.1 < c ∧ FitsAt c e.2) (d b : ℕ) :
    (printLine c V).map (fun x => (x.1, Tree.map (shiftVal c d) x.2)) =
      printLine (c+d) (V.map (moved c b)) := by
  simp only [printLine,List.map_map]
  apply List.map_congr_left
  rintro ⟨i,p⟩ hi
  obtain ⟨u,v⟩ := h _ hi
  simp only [Function.comp_apply,moved_fixed u v,outer_shift le_rfl,rename_fixed v c d le_rfl,
    show shift c d c = c+d by simp [shift]]

def blockStep (T : Tape) (j c : ℕ) (A V : Line) :=
  stage c (j-c) (printLine j A) (printLine c V) ((tapeCols T j).drop (c+1))

theorem iter_append (f : ℕ → Forest → Forest) (h : ∀ i z, (f i z).cols = (f i .empty).cols ++ z.cols)
    (n : ℕ) (z : Forest) :
    (iterDown f n z).cols = (iterDown f n .empty).cols ++ z.cols := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [iterDown,iterDown,ih,ih (f _ .empty),h,List.append_assoc]

theorem block_append (n : ℕ) :
    let f := blockStep T j c A V
    (iterDown f (n+1) .empty).cols = (iterDown f n .empty).cols ++ (f (n+1) .empty).cols := by
  exact iter_append (blockStep T j c A V) (by intros; simp [blockStep,stage,Tree.cols,Tree.empty]) n _

theorem block_first (hc : c < j) (h : ∀ e ∈ V, e.1 < c ∧ FitsAt c e.2) (n : ℕ) :
    (blockStep T j c A V (n+1) .empty).cols =
      printLine (j+n*(j-c)) ((A ++ V).map (moved c (n*(j-c)))) ::
      ((tapeCols T j).drop (c+1)).map (Tree.mapCol (shiftVal c ((n+1)*(j-c)))) := by
  simp only [blockStep,stage,Tree.cols,Tree.empty,Nat.add_sub_cancel,List.append_nil,
    shift_line hc.le,shift_donor h _ (n*(j-c)),List.map_append,
    show c+(n+1)*(j-c) = j+n*(j-c) by rw [Nat.succ_mul]; omega]
  simp [printLine]

end R5KCollapse
