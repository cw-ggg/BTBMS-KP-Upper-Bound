import R4ForestQB
import R4HistoryPhysical

/-! Specialize the reference `expand` to a bare control with an inner donor.
The outer prefix and preceding heads are completely arbitrary. -/
set_option autoImplicit false
namespace QB.History.Phys
open BTBMS
abbrev F := BTBMS.Forest

def frame (O : List Column) (S : Column) (y : Nat) (H : List Column) : F :=
  .node (O ++ [S ++ [(y,.node H)]])

def control (T : Column) (r : Nat) : Column := T ++ [(r,.empty)]

private theorem last_map {α : Type} (f g : α → α) (a : α) (l : List α) :
    mapLast f g (l ++ [a]) = l.map f ++ [g a] := by
  induction l with
  | nil => simp [mapLast]
  | cons b l ih =>
    have he := List.append_ne_nil_of_right_ne_nil l (List.cons_ne_nil a [])
    rw [List.cons_append,List.map_cons,List.cons_append,← ih]
    generalize l ++ [a] = t at *
    cases t with
    | nil => contradiction
    | cons => rw [mapLast]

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

variable {O D : List Column} {S T : Column} {c r y n : Nat}

private theorem tail_frame : tailLayer (frame O S y (D ++ [control T r])) = 1 := by
  rw [frame,tailLayer,tail_cols,tail_col,tailLayer,tail_cols,control,tail_col]
  simp [Tree.empty,tailLayer,tailLayerCols]

private theorem next_frame (H : List Column) : nextLayer (frame O S y H) = .node H := by
  simp [nextLayer,lastEntry?,frame,Tree.cols]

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

private theorem replace_frame (Z : F) (K : Column) :
    replaceAt 0 0 Z 1 (frame O S y (D ++ [K])) = frame O S y (D ++ Z.cols) := by
  have e : Tree.mapCol (shiftVal 0 0) = id := funext map_col_zero
  have e' : (fun (p,H) => (shiftVal 0 0 p, Tree.map (shiftVal 0 0) (H : F))) = id := by
    funext x; cases x; simp [shiftVal,map_zero]
  rw [frame,replaceAt,last_map,last_map]
  simp only [replace_last,e,e']
  simp [frame,shiftVal]

private theorem root_frame (hc : c < D.length) :
    rootLayer (frame O S y (D ++ [control T r])) (O.length+1+c) 1 = some (1,c) := by
  simp only [rootLayer,rootLayerAux,next_frame]
  simp [frame, Tree.cols, nextLayer, lastEntry?,control]
  split
  · omega
  · rw [if_pos (by omega)]

private theorem ordinary_frame :
    isSpecial (frame O S y (D ++ [control T (O.length+1+c)])) 1 = false := by
  simp only [isSpecial,skipLayers,next_frame,Tree.cols,List.getLast?_concat]
  cases T with
  | nil => simp [control,frame,leftCount,Tree.cols,Tree.empty]; omega
  | cons x T => cases T <;> simp [control]

def stage (r b : Nat) (T U : Column) (V : List Column) (i : Nat) (Z : F) : F :=
  .node ((Tree.mapCol (shiftVal r ((i-1)*b)) T ++
    U.map (fun x => (x.1, Tree.map (shiftVal r (i*b)) x.2))) ::
      (V.map (Tree.mapCol (shiftVal r (i*b))) ++ Z.cols))

def rest (D : List Column) (c r : Nat) (T : Column) : Column :=
  let K := D.getD c []
  K.drop (rootAppendingStart K r (control T r) (r + (D.length-c)))

theorem expand_frame (hc : c < D.length) (n : Nat) :
    let r := O.length+1+c
    expand (frame O S y (D ++ [control T r])) n = some (frame O S y (D ++
      (iterDown (stage r (D.length-c) T (rest D c r T) (D.drop (c+1))) n .empty).cols)) := by
  let r := O.length+1+c
  let E := frame O S y (D ++ [control T r])
  have h : E.cols ≠ [] := by simp [E,frame,Tree.cols]
  have ht : tailNum E 1 = r + (D.length-c) := by
    simp only [tailNum,skipLayers,leftCount,E,next_frame]
    simp [frame,Tree.cols,r]; omega
  have hr : rootAt E 1 = r := by simp [rootAt,E,skipLayers,next_frame,lastEntry?,Tree.cols,control]
  dsimp only
  rw [expand]
  simp only [tail_frame,ordinary_frame, show (1 : Int).toNat = 1 by rfl]
  split
  · exact False.elim (h (by assumption))
  simp only [if_neg (by decide : ¬ (1 : Int) < 0), Bool.false_eq_true, if_false]
  rw [hr,ht,root_frame hc]
  have hne : c ≠ D.length := Nat.ne_of_lt hc
  have hd : (D ++ [control T r]).getD c [] = D.getD c [] := by
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_left hc]
  have hz : (control T r).dropLast = T := List.dropLast_concat
  have colsNode : ∀ H : List Column, (Tree.node H).cols = H := fun _ => rfl
  have body : ∀ i Z D', ascendReplace r i (some ((↑(1:Nat) : Int)-↑(1:Nat))) Z
      (.node (D' ++ [control T (O.length+1+c)])) =
      .node (D'.map (Tree.mapCol (shiftVal r i)) ++ Z.cols) :=
    fun _ _ _ => replace_last _ _ _ _
  change (D ++ [control T (O.length+1+c)]).getD c [] = D.getD c [] at hd
  change (control T (O.length+1+c)).dropLast = T at hz
  simp only [Nat.lt_irrefl,if_false,skipLayers,next_frame,colsNode,List.length_append,
    List.length_cons,List.length_nil,Nat.add_sub_cancel,bne_iff_ne,if_pos hne,
    Nat.sub_self,hd,List.getLast?_concat,Option.getD_some, hz, Nat.add_sub_cancel_left,
    List.drop_append_of_le_length (show c+1 ≤ D.length by omega),replace_frame]
  simp only [body,colsNode]
  rfl

private theorem iter_head (f : Nat → F → F) (Z : F) (n : Nat) :
    iterDown f (n+1) Z = f 1 (iterDown (fun i => f (i+1)) n Z) := by
  induction n generalizing Z with
  | zero => rfl
  | succ n ih =>
    rw [iterDown,ih]
    rfl

variable {u b : Nat} {V P : Word Nat} {a d : Row Nat}

/-- `T` is the retained shell, `U` the unused donor heads. -/
def Seam (u c b : Nat) (T U : Column) (a : Row Nat) := ∀ i,
  Tree.mapCol (shiftVal (u+1+c) (i*b)) T ++
    U.map (fun x => (x.1,Tree.map (shiftVal (u+1+c) ((i+1)*b)) x.2)) =
    col u (copyAt c b i a)

theorem iter_blocks (h : Supported (· < u) V) {U : Column} (e : Seam u c b T U a)
    (n : Nat) :
    (iterDown (stage (u+1+c) b T U (V.map (col u))) n .empty).cols =
    (blocks (copyAt c b) a V 0 n).map (col u) := by
  let f := stage (u+1+c) b T U (V.map (col u))
  suffices aux : ∀ i, (iterDown (fun j => f (i+j)) n .empty).cols =
      (blocks (copyAt c b) a V i n).map (col u) by
    simpa [f] using aux 0
  induction n with
  | zero => intro i; rfl
  | succ n ih =>
    intro i
    rw [iter_head, blocks, List.map_cons, List.map_append]
    have eq : (fun j => f (i+(j+1))) = (fun j => f (i+1+j)) := by
      funext j; rw [Nat.add_comm j, Nat.add_assoc]
    rw [eq]
    unfold f at *
    rw [stage,Tree.cols,Nat.add_sub_cancel,e,ih]
    congr 2
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro r hr
    exact inner_shift (fun x hx => h x ⟨r,hr,hx⟩) _ _ _

def inside (O : List Column) (S : Column) (y : Nat) (P : Word Nat) : F :=
  frame O S y (height O.length P).cols

def prepared (O : List Column) (S : Column) (y : Nat) (P : Word Nat) (T : Column) (c : Nat) : F :=
  frame O S y ((height O.length P).cols ++ [control T (O.length+1+c)])

theorem expand_cut (h : Supported (· < O.length) P) (hd : (root :: P)[c]? = some d)
    (e : ∀ r t, Seam O.length c (P.length+1-c) T
      ((col O.length d).drop (rootAppendingStart (col O.length d) r (control T r) t)) a)
    (n : Nat) :
    expand (prepared O S y P T c) (n+1) = some (inside O S y (P ++ cut P c a n)) := by
  let D := (height O.length P).cols
  have he : D.length = P.length+1 := by simp [D,height,Tree.cols]
  have hc : c < D.length := by
    rw [he]; exact (List.getElem?_eq_some_iff.mp hd).choose
  have hd' : D.getD c [] = col O.length d := by
    simp only [D,height,Tree.cols,List.getD_eq_getElem?_getD,List.getElem?_map,hd,Option.getD_some,Option.map_some]
  have ht : D.drop (c+1) = (P.drop c).map (col O.length) := by
    simp [D,height,Tree.cols,List.map_drop]
  have hs : Supported (· < O.length) (P.drop c) :=
    fun x ⟨r,hr,g⟩ => h x ⟨r,List.mem_of_mem_drop hr,g⟩
  change expand (frame O S y (D ++ [control T (O.length+1+c)])) (n+1) = _
  rw [expand_frame hc]
  simp only [rest,hd',he,ht,iter_blocks hs (e _ _)]
  simp [D,inside,height,cut,Tree.cols]

theorem fixed_copy (h : Fits c d) (b i : Nat) : copyAt c b i d = d := by
  have he := h.early
  rcases d with ⟨_|p,_|_|q⟩ <;>
    simp [Early,copyAt,moveRow,moveSecond,shift] at * <;>
    omega

private theorem empty_scan (d : Row Nat) (u r t : Nat) :
    rootAppendingStart (col u d) r (control [] r) t = 0 := by
  simp [rootAppendingStart,col,control,scanCount]

private theorem one_scan (d : Row Nat) (u r t v : Nat) :
    rootAppendingStart (col u d) r (control [(v,.empty)] r) t = 1 := by
  have h : keyCmp (relKey r .empty) (relKey t .empty) = .eq := rfl
  simp [rootAppendingStart,col,control,scanCount,h]

/-- First cut after trimming to the first control. The second parent of the
old last row is immaterial. This also covers c = 0, the real dummy row. -/
theorem expand_first (hp : Valid P) (h : Supported (· < O.length) P)
    (hd : (root :: P)[c]? = some d) (n : Nat) :
    expand (prepared O S y P [] c) (n+1) = some (inside O S y (P ++ cut P c d n)) := by
  apply expand_cut h hd
  intro r t i
  rw [empty_scan,fixed_copy (donor hp hd)]
  rfl

/-- Second cut from the intact last row. One query head is consumed. -/
theorem expand_second (hp : Valid P) (h : Supported (· < O.length) P)
    (hd : (root :: P)[c]? = some d) (p n : Nat) :
    expand (inside O S y (P ++ [⟨some p, .pos c⟩])) (n+1) =
      some (inside O S y (P ++ cut P c ⟨some p,d.second⟩ n)) := by
  have eq : inside O S y (P ++ [⟨some p, .pos c⟩]) =
      prepared O S y P [(O.length+1+p,.empty)] c := by
    simp [inside,prepared,height,Tree.cols,col,control,left,right]
  rw [eq]
  apply expand_cut h hd
  intro r t i
  have he := congrArg Row.second (fixed_copy (donor hp hd) (P.length+1-c) i)
  rw [one_scan]
  change moveSecond id (shift c (i*(P.length+1-c))) d.second = d.second at he
  simp only [copyAt,moveRow,he,col,Tree.mapCol,left,Option.map_some]
  have es := shift_left O.length c (i*(P.length+1-c)) (some p)
  simp only [left,Option.map_some] at es
  rw [es]
  rfl

private theorem erase_outer (hr : r ≤ O.length) (p : Nat) :
    expand (frame O S y (D ++ [control [(p,.empty)] r])) 0 = some (frame O S y D) := by
  let E := frame O S y (D ++ [control [(p,.empty)] r])
  have h : E.cols ≠ [] := by simp [E,frame,Tree.cols]
  have hR : rootLayer E r 1 = some (0,r) := by
    simp [rootLayer,rootLayerAux,E,frame,Tree.cols,Nat.lt_succ_of_le hr]
  have hn : rootAt E 1 = r := by simp [rootAt,E,skipLayers,next_frame,lastEntry?,Tree.cols,control]
  have he : isSpecial E 1 = false := by simp [isSpecial,E,skipLayers,next_frame,Tree.cols,control]
  rw [expand]
  split
  · exact False.elim (h (by assumption))
  simp only [E] at he hn hR
  simp only [tail_frame,show (1 : Int).toNat = 1 by rfl, he, Bool.false_eq_true,
    if_neg (by decide : ¬ (1 : Int) < 0), if_false,hn,hR]
  simp [iterDown,replace_frame,Tree.empty,Tree.cols]

/-- Direct deletion. A bare two-head row is never special. The owner-root
exception in `expand` cannot fire for index zero. -/
theorem expand_erase (h : Supported (· < O.length) (P ++ [a]))
    (hv : Valid (P ++ [a])) :
    expand (inside O S y (P ++ [a])) 0 = some (inside O S y P) := by
  let D := (height O.length P).cols
  let p := left O.length a.first
  have e : inside O S y (P ++ [a]) =
      frame O S y (D ++ [control [(p,.empty)] (right O.length a.second)]) := by
    simp [D,p,inside,height,Tree.cols,col,control]
  rw [e]
  cases eq : a.second with
  | star => exact erase_outer (Nat.le_refl _) _
  | label x => exact erase_outer (Nat.le_of_lt (h x ⟨a,by simp,eq⟩)) _
  | pos c =>
    have hc := (valid_last.mp hv).2.early.2 _ eq
    have hd : c < D.length := by simpa [D,height,Tree.cols] using hc
    rw [right,expand_frame hd]
    simp [D,inside,iterDown,Tree.empty,Tree.cols]
#print axioms expand_frame
#print axioms expand_first
#print axioms expand_second
end QB.History.Phys
