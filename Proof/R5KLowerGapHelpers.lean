import R5KLowerGapPrice

/-! 甲 §§6.1–6.2. The initial marked configuration and arbitrary replenishment
at that configuration, including the unused inherited head in every helper. -/
set_option autoImplicit false
namespace R5KLowerGap.Helpers
open BTBMS R4Validity QB.History.Phys

def first : List Column := [[],[(0,price 1 6)],[(1,price 2 6)]]
def ctrl : Forest := .node (first ++ [[(2,price 3 2),(2,.empty)]])
def path : List ℕ := [1,1,0,1,1,0,0,1,1,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,1,0,0,0,1,0,2,0,1,0,1,0,0,0,1,0,0,0,1]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 28000 in
theorem start : follow star path = some ctrl := by
  apply follow_raw _ starStd
  simp only [star,price,ctrl,first,List.cons_append,List.nil_append,enc_node,List.map_cons,
    List.map_nil,R4Validity.col,cell,enc_empty,List.replicate_succ,List.replicate_zero]
  decide +kernel

def row (i : ℕ) : Column := [(2+i,price (3+i) 2),(1,price (3+i) 6)]
def supply (n : ℕ) : Forest := .node (first ++ (List.range n).map row)

def shifted (v : ℕ) (i k : ℕ) : Forest := .node [
  [(v+i,.node [[(v+1+i,.empty)]])],[(v+1+i,.node [List.replicate k (v+2+i,.empty)])]]

def step (i : ℕ) (z : Forest) : Forest := .node ([(2+(i-1),shifted 3 (i-1) 2),
  (1,shifted 2 i 6)] :: z.cols)

theorem norm (i k v : ℕ) : shifted v i k = price (v+i) k := by
  simp [shifted,price,show v+1+i = v+i+1 by omega,show v+2+i = v+i+2 by omega]


theorem blocks (n : ℕ) (z : Forest) :
    (iterDown step n z).cols = (List.range n).map row ++ z.cols := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [iterDown,ih,List.range_succ,List.map_append,List.append_assoc]
    simp [step,Tree.cols,row,norm,show 2+(n+1) = 3+n by omega]

set_option maxRecDepth 10000 in
theorem grow (n : ℕ) : expand ctrl n = some (supply n) := by
  simp [expand,ctrl,first,price,tailLayer,tailLayerCols,tailLayerCol,Tree.cols,Tree.empty,
    isSpecial,rootLayer,rootLayerAux,rootAt,skipLayers,tailNum,leftCount,lastEntry?,
    rootAppendingStart,scanCount,replaceAt,ascendReplace,Tree.mapCol,List.replicate_succ,
    Tree.map,Tree.mapCols,shiftVal,relKey,keyCmp,Tree.cmp,Tree.cmpCols,Tree.cmpCol,keyLabelCmp]
  change Tree.node (first ++ (iterDown step n .empty).cols) = _
  rw [blocks,show (Tree.empty : Forest).cols = [] from rfl,List.append_nil]; rfl

theorem reachable (n : ℕ) : NonemptyReach star (supply n) :=
  (show Reach star ctrl from ⟨path,start⟩).then_pos (.single (grow n))

def fee := relKey 1 (price 1 2)

theorem cheaper : fee < mark ∧ mark < top := by decide +kernel

theorem normFee (u : ℕ) : relKey u (price u 2) = fee := by
  simp [price,fee,relKey_eq_map,Tree.map,Tree.mapCols,Tree.mapCol,relLabel,Tree.empty,List.replicate_succ]

def head (E : Forest) (q : Key) (i j : ℕ) :=
  ∃ H T, E.cols[i]? = some ((j,H) :: T) ∧ q ≤ relKey i H

abbrev link (E : Forest) (q : Key) := Relation.TransGen (head E q)

theorem initial : link star top 1 0 ∧ link star top 2 1 ∧ link star mark 3 2 := by
  exact ⟨.single ⟨price 1 6,[],rfl,le_rfl⟩,.single ⟨price 2 6,[],rfl,by decide⟩,
    .single ⟨price 3 3,[],rfl,by decide⟩⟩

theorem get (n i : ℕ) (h : i < n) : (supply n).cols[3+i]? = some (row i) := by
  change (first ++ _)[first.length+i]? = _
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_map,
    List.getElem?_range h]; rfl

theorem all (n i j : ℕ) (len : i ≤ n) (lt : j < i) : link (supply n) fee (2+i) (2+j) := by
  induction i with
  | zero => omega
  | succ i ih =>
    have e : head (supply n) fee (2+(i+1)) (2+i) := by
      rw [show 2+(i+1) = 3+i by omega]
      exact ⟨_,_,get n i len,(normFee _).ge⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl|l
    · exact .single e
    exact .head e (ih (by omega) l)

#print axioms all
#print axioms reachable
end R5KLowerGap.Helpers
