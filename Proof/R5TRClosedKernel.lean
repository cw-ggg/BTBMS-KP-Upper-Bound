import R5TRClosedCap
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5TRClosed
open BTBMS BTBMS.Scan BTBMS.Closure
variable {E : Forest} {l r t : ℕ}

def chunk (E : Forest) (l r : ℕ) : Forest := .node ((E.cols.take r).drop (l+1))

theorem splitAtEmpty (z : E.cols[l]? = some []) (u : l < r) :
    E.cols.drop l = [] :: ((chunk E l r).cols ++ E.cols.drop r) := by
  have lt := (List.getElem?_eq_some_iff.mp z).choose
  have h := congrArg (List.drop l) (List.take_append_drop r E.cols).symm
  have b : l < (E.cols.take r).length := by simp; omega
  rw [List.drop_append_of_le_length b.le,List.drop_eq_getElem_cons b,List.getElem_take,
    (List.getElem?_eq_some_iff.mp z).choose_spec,List.cons_append] at h
  exact h

theorem nodeCols (L : List Column) : (Tree.node L : Forest).cols = L := rfl

theorem formula (std : IsStd E) (u : l < r) (z : E.cols[l]? = some [])
    (next : E.cols[r]? = some []) (fill : Filled E l r) :
    (Tree.node (E.cols.drop r) : Forest) < shift l (r-l) (.node (E.cols.drop l)) := by
  have sc := stopData_litCap (rise next l)
  simp only [List.take_zero] at sc
  obtain ⟨sd,rd,a,b,_,c⟩ := success std u z next fill
  rw [sc] at a
  cases a
  obtain ⟨f,layer,idx,_,_,_,cur,owner⟩ := rootData_spec sc b
  simp only [queryKeys,List.map_nil,cursor_nil_right] at cur
  have root : rd.col = top l := Option.some.inj (f.symm.trans (resolveTop u))
  rw [root] at layer idx owner
  have keep : litCap E (top r) 0 l = .node (E.cols.take r ++ [[(l,Tree.empty)]]) := by
    rw [litCap,litCapBody,topCol,next]
    cases E; rfl
  have w := (List.getElem?_eq_some_iff.mp next).choose
  have lh : l < (E.cols.take r).length := by simp; omega
  have own : rd.owner ≠ true := by
    intro h
    obtain ⟨F,g,t⟩ := owner.mp h
    rw [keep] at g
    cases g
    simp only [nodeCols,List.length_append,List.length_singleton] at t
    omega
  have k : (E.cols.take r)[l] = [] := by rw [List.getElem_take]; exact (List.getElem?_eq_some_iff.mp z).choose_spec
  simp only [kernel,if_neg own,localSuffix,unconsumed,rootCol,rootForest,Tree.colAt,
    holeDepth,colDepth,period,layer,idx,cur,root,numTop,top,keep,Tree.forestAt,Option.getD_some,
    Option.bind_some,List.drop_zero,Nat.sub_self,List.nil_append,nodeCols,List.getElem?_append_left lh,
    List.getElem?_eq_getElem lh,k,List.drop_append_of_le_length (show l+1 ≤ (E.cols.take r).length from lh)] at c
  rw [replaceAt.eq_2 _ _ _ _ (by simp),List.dropLast_concat] at c
  rw [splitAtEmpty z u,shift,Tree.map,treeMapCols_eq_map,List.map_cons,List.map_append]
  simpa only [shift,Tree.map,treeMapCols_eq_map,Tree.cols,chunk,Tree.mapCol,List.map_nil] using c

def clean (B : List Column) : Prop := ∀ b ∈ B, b ≠ []
def edge (C : List Column) : Prop := C = [] ∨ ∃ s, C = [] :: s

theorem trim {A B C D : List Column} (h : clean B) (e : edge C)
    (lt : Tree.cmpCols compare (B ++ D) (A ++ C) = .lt) :
    (Tree.node B : Forest) < Tree.node A ∨ B = A ∧ Tree.cmpCols compare D C = .lt := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => exact .inr ⟨rfl,lt⟩
    | cons b B =>
      rcases e with rfl|⟨_,rfl⟩
      · cases lt
      cases b with
      | nil => exact (h _ (by simp) rfl).elim
      | cons => cases lt
  | cons a A ih =>
    cases B with
    | nil => exact .inl rfl
    | cons b B =>
      simp only [List.cons_append,Tree.cmpCols] at lt
      change Tree.cmpCols compare (b::B) (a::A) = .lt ∨ _
      rw [Tree.cmpCols]
      cases eq : Tree.cmpCol compare b a with
      | lt => exact .inl rfl
      | gt => rw [eq] at lt; cases lt
      | eq =>
        rw [eq] at lt
        rcases ih (fun _ w => h _ (.tail _ w)) lt with first|⟨rfl,g⟩
        · exact .inl first
        have same : (Tree.node [b] : Forest) = Tree.node [a] := by
          apply le_antisymm
          · change Tree.cmpCols compare [b] [a] ≠ .gt
            rw [Tree.cmpCols,eq]; decide
          apply le_of_not_gt
          change Tree.cmpCols compare [b] [a] ≠ .lt
          rw [Tree.cmpCols,eq]; decide
        cases same
        exact .inr ⟨rfl,g⟩

theorem filledClean (fill : Filled E l r) : clean (chunk E l r).cols := by
  rintro _ h rfl
  obtain ⟨i,b⟩ := List.mem_iff_getElem?.mp h
  rw [chunk,nodeCols,List.getElem?_drop] at b
  have e := (List.getElem?_eq_some_iff.mp b).choose
  rw [List.length_take] at e
  rw [List.getElem?_take_of_lt (by omega)] at b
  obtain ⟨p,u⟩ := fill (l+1+i) (by omega) (by omega)
  simp [parents,topCol,b] at u

theorem physical (std : IsStd E) (u : l < r) (z : E.cols[l]? = some [])
    (next : E.cols[r]? = some []) (fill : Filled E l r) (rt : r < t) (last : Filled E r t) :
    chunk E r t ≤ shift l (r-l) (chunk E l r) := by
  have lt := formula std u z next fill
  rw [splitAtEmpty z u,splitAtEmpty next rt,shift,Tree.map,treeMapCols_eq_map,List.map_cons,List.map_append] at lt
  let S := Tree.mapCol (shiftVal l (r-l))
  have e : edge (([] :: ((chunk E r t).cols ++ E.cols.drop t)).map S) := .inr ⟨_,rfl⟩
  rcases trim (A:=(chunk E l r).cols.map S) (D:=E.cols.drop t) (filledClean last) e lt with l'|⟨h,_⟩
  · rw [shift,chunk,chunk,Tree.map,treeMapCols_eq_map]; exact l'.le
  rw [shift,chunk,chunk,Tree.map,treeMapCols_eq_map]; exact (congrArg Tree.node h).le
end R5TRClosed
