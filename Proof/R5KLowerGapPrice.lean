import R5KLowerGapCut

/-! The actual family J_(n+1) of closed prices. -/
set_option autoImplicit false
namespace R5KLowerGap
open BTBMS R4Validity TBMSY.BTBMS.NER QB.History.Phys

def prep : Forest := .node [[],[(0,.node [[(1,.node [[(2,.empty)]])],
  [(2,.node [List.replicate 5 (3,.empty)]),(2,.empty)]])]]

def toPrep : List ℕ := [0,0,0,0,0,0,0,0,0,0,1,1,0,1,1,0,0,1,1,0,0,0,1,1,0,1,0,0,0,1,0,1,0,0,0,1,0,1,0,0,0,1,0,1,0,0,0,1,0]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem prepare : follow star toPrep = some prep := by
  apply follow_raw _ starStd
  simp only [star,price,prep,enc_node,List.map_cons,List.map_nil,R4Validity.col,cell,enc_empty,
    List.replicate_succ,List.replicate_zero]
  decide +kernel

def unitCol (u i : ℕ) : Column := [(u+1+i,.node [List.replicate 5 (u+2+i,.empty)])]

def heightJ (u n : ℕ) : Forest := .node ([(u,.node [[(u+1,.empty)]])] ::
  (List.range n).map (unitCol u))

def one (T : Forest) : Forest := .node [[],[(0,T)]]

private def step (j : ℕ) (s : Forest) : Forest :=
  .node (unitCol 1 (j-1) :: s.cols)

private theorem blocks (n : ℕ) (s : Forest) :
    (iterDown step n s).cols = (List.range n).map (unitCol 1) ++ s.cols := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [iterDown,ih,List.range_succ,List.map_append,List.append_assoc]
    simp [step,Tree.cols]

set_option maxRecDepth 9000 in
theorem expand_all (n : ℕ) : BTBMS.expand prep n = some (one (heightJ 1 n)) := by
  simp [BTBMS.expand,prep,tailLayer,tailLayerCols,tailLayerCol,Tree.cols,Tree.empty,
    isSpecial,nextLayer,rootLayer,rootLayerAux,rootAt,skipLayers,tailNum,leftCount,lastEntry?,
    rootAppendingStart,scanCount,replaceAt,ascendReplace,Tree.mapCol,List.replicate_succ,
    mapLast,Tree.map,Tree.mapCols,shiftVal,relKey,keyCmp,Tree.cmp,Tree.cmpCols,Tree.cmpCol,keyLabelCmp]
  change one (.node ([(1,.node [[(2,.empty)]])] :: (iterDown step n .empty).cols)) = _
  rw [blocks,show (Tree.empty : Forest).cols = [] from rfl,List.append_nil]; rfl

theorem generated (n : ℕ) : IsStd (one (heightJ 1 n)) ∧ one (heightJ 1 n) < star := by
  have a : NonemptyReach star prep := ⟨toPrep,by decide,prepare⟩
  have b := a.reach.then_pos (.single (expand_all n))
  exact ⟨b.reach.std starStd,R5KUpper.reach_lt starStd (by decide) b⟩
private theorem before (l r : List Column) (a : Column) :
    Tree.cmpCols compare l (l ++ a :: r) = .lt := by
  induction l with
  | nil => rfl
  | cons u t ih => rw [List.cons_append,Tree.cmpCols,Tree.cmpCol_self,Ordering.eq_then,ih]

theorem heights (u : ℕ) : StrictMono (heightJ u) := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold heightJ
  rw [List.range_succ,List.map_append,List.map_singleton,← List.cons_append]
  exact before _ [] _

theorem relocate (u n : ℕ) : relKey u (heightJ u n) = relKey 0 (heightJ 0 n) := by
  have rows (l : List ℕ) :
      Tree.mapCols (relLabel u) (l.map (unitCol u)) = Tree.mapCols (relLabel 0) (l.map (unitCol 0)) := by
    induction l with
    | nil => rfl
    | cons a t ih =>
      rw [List.map_cons,List.map_cons,Tree.mapCols,Tree.mapCols,ih]
      simp [unitCol,Tree.mapCol,Tree.empty,Tree.map,Tree.mapCols,List.replicate_succ,relLabel,
        show ¬ u+1+a < u by omega,show ¬ u+2+a < u by omega,
        show u+1+a-u = 1+a by omega,show u+2+a-u = 2+a by omega]
  simp only [heightJ,relKey_eq_map,Tree.map,Tree.mapCols,rows]
  simp [Tree.mapCol,Tree.empty,Tree.map,Tree.mapCols,relLabel]

def J (n : ℕ) : Key := relKey 1 (heightJ 1 (n+1))
def top : Key := relKey 1 (price 1 6)
def mark : Key := relKey 1 (price 1 3)

theorem prices : StrictMono J := fun _ _ e => (relKey_lt_iff 1 _ _).mpr (heights _ (Nat.succ_lt_succ e))

theorem between (i : ℕ) : mark < J i ∧ J i < top := by
  unfold mark J top
  rw [relKey_lt_iff,relKey_lt_iff,heightJ,List.range_succ_eq_map,List.map_cons]
  exact ⟨rfl,rfl⟩

#print axioms expand_all
#print axioms relocate
#print axioms between
end R5KLowerGap
