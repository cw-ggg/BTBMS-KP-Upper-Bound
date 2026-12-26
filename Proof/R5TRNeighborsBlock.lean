import R5TRNeighborsKernel
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5TRNeighbors.Native
open BTBMS BTBMS.Scan BTBMS.Closure
variable {E H : Forest} {e : EntryAddr} {l r t : ℕ}

theorem boundaryCmp {A B C D : List Column} {x : Column}
    (bound : ∀ b ∈ B, Tree.cmpCol compare b x = .gt)
    (less : Tree.cmpCols compare (B ++ D) (A ++ x :: C) = .lt) :
    Tree.cmpCols compare B A ≠ .gt := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => decide
    | cons b B => simp only [List.cons_append,List.nil_append,Tree.cmpCols,bound b (by simp)] at less; cases less
  | cons a A ih =>
    cases B with
    | nil => rw [Tree.cmpCols]; decide
    | cons b B =>
      simp only [List.cons_append,Tree.cmpCols] at less ⊢
      cases eq : Tree.cmpCol compare b a with
      | lt => exact fun h => Ordering.noConfusion h
      | eq => rw [eq] at less; exact ih (fun y h => bound y (.tail _ h)) less
      | gt => rw [eq] at less; cases less

theorem peel {A B C D : List Column} {x : Column} (ne : A ≠ [])
    (bound : ∀ i b, 0 < i → B[i]? = some b → Tree.cmpCol compare b x = .gt)
    (less : (Tree.node (B ++ D) : Forest) < Tree.node (A ++ x :: C)) :
    (Tree.node B : Forest) ≤ Tree.node A := by
  change Tree.cmpCols compare (B ++ D) (A ++ x :: C) = .lt at less
  change Tree.cmpCols compare B A ≠ .gt
  cases A with
  | nil => exact (ne rfl).elim
  | cons a A =>
    cases B with
    | nil => rw [Tree.cmpCols]; decide
    | cons b B =>
      simp only [List.cons_append,Tree.cmpCols] at less ⊢
      cases eq : Tree.cmpCol compare b a with
      | lt => exact fun h => Ordering.noConfusion h
      | eq =>
        rw [eq] at less
        apply boundaryCmp _ less
        intro y h
        obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp h
        exact bound (i+1) _ (by omega) h
      | gt => rw [eq] at less; cases less

theorem headAt (hs : E.heightAt e = some H) {q : ℕ} {b : Column} (c : H.cols[t]? = some b)
    (p : (parents E (atCol e t))[0]? = some q) : ∃ F rest, b = (q,F) :: rest := by
  simp only [parents,Tree.colAt,Tree.forestAt_heightPath,hs,Option.bind_some,c,Option.getD_some] at p
  cases b with
  | nil => cases p
  | cons a b => obtain ⟨j,F⟩ := a; cases p; exact ⟨_,_,rfl⟩

def segment (H : Forest) (l r : ℕ) : Forest := .node ((H.cols.take r).drop l)

theorem block (std : IsStd E) (hs : E.heightAt e = some H) (u : l < r) (w : r < H.cols.length)
    (first : (parents E (atCol e l))[0]? = some (e.col.num 0))
    (next : (parents E (atCol e r))[0]? = some (e.col.num 0))
    (inner : ∀ i, l < i → i < r → ∃ p, (parents E (atCol e i))[0]? = some p ∧ e.col.num 0 < p)
    (right : ∀ i, r < i → i < t → ∃ p, (parents E (atCol e i))[0]? = some p ∧ e.col.num 0 < p) :
    segment H r t ≤ shift ((atCol e l).num 0) (r-l) (segment H l r) := by
  have g := formula std hs u w first next inner
  have body : H.cols.drop l = (H.cols.take r).drop l ++ H.cols.drop r := by
    have h := congrArg (List.drop l) (List.take_append_drop r H.cols).symm
    rwa [List.drop_append_of_le_length (by simp; omega)] at h
  have b : H.cols.drop r = (H.cols.take t).drop r ++ (H.cols.drop r).drop (t-r) := by
    rw [List.drop_take,List.take_append_drop]
  rw [body,shift,Tree.map,treeMapCols_eq_map,List.map_append] at g
  conv at g => lhs; rw [b]
  conv at g => rhs; arg 1; rhs; rw [List.drop_eq_getElem_cons w,List.map_cons]
  rw [segment,segment,shift,Tree.map,treeMapCols_eq_map]
  refine peel (by simp; omega) ?_ g
  intro i c hi he
  rw [List.getElem?_drop] at he
  have lt : r+i < t := by have := (List.getElem?_eq_some_iff.mp he).choose; simp at this; omega
  rw [List.getElem?_take_of_lt lt] at he
  obtain ⟨p,h,above⟩ := right (r+i) (by omega) lt
  obtain ⟨F,rest,rfl⟩ := headAt hs he h
  obtain ⟨J,tail,eq⟩ := headAt hs (List.getElem?_eq_getElem w) next
  rw [eq,Tree.mapCol,Tree.cmpCol,shiftVal,if_neg (not_le.mpr (parent_lt_num (std_inL std).1 first)),
    Nat.compare_eq_gt.mpr above]
  rfl
end R5TRNeighbors.Native
