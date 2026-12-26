import R5UpperSeedsRanks
import R5UpperKernel

/-! The first two closed segments, including the infinite segment I₁. -/
set_option autoImplicit false
namespace R5UpperSeeds
open R5AdmissibleDomain BTBMS BTBMS.Closure
open R4Forest.Histories (value represented)
open R5AdmissibleDomain.Words
open R5UpperKernel (weak_pr value_pr)

def blanks (n : ℕ) : Forest := .node (List.replicate n [])

private theorem seedOne (n : ℕ) : BTBMS.expand (seed 1) n = some (blanks (n+1)) := by
  let add := fun (_ : ℕ) (z : Forest) => Tree.node ([] :: z.cols)
  have run (k i : ℕ) : iterDown add k (blanks i) = blanks (k+i) := by
    induction k generalizing i with
    | zero => simp [iterDown]
    | succ k ih =>
      rw [iterDown,show add (k+1) (blanks i) = blanks (i+1) from
        (show Tree.node ([] :: List.replicate i []) = blanks (i+1) by
          rw [blanks,List.replicate_succ]),ih,show k+(i+1)=k+1+i by omega]
  simp [expand,seed,branch,Tree.cols,tailLayer,tailLayerCols,tailLayerCol,Tree.empty,isSpecial,tailNum,rootAt,rootLayer,rootLayerAux,leftCount,skipLayers,lastEntry?,rootAppendingStart,scanCount,ascendReplace,replaceAt,Tree.mapCol]
  change Tree.node ([] :: (iterDown add n (blanks 0)).cols) = _
  rw [run,Nat.add_zero,blanks,blanks,List.replicate_succ]
  rfl

private theorem below (n : ℕ) (x : Forest) (h : x ≤ blanks n) : ∃ k, x = blanks k := by
  obtain ⟨l⟩ := x
  induction n generalizing l with
  | zero => exact ⟨0,le_antisymm h (empty_le_forest _)⟩
  | succ n ih =>
    rw [blanks,List.replicate_succ] at h
    match l with
    | [] => exact ⟨0,rfl⟩
    | (_::_) :: _ => exact (not_lt.mpr h rfl).elim
    | [] :: t =>
      obtain ⟨k,e⟩ := ih t (le_of_not_gt fun a => not_lt.mpr h a)
      exact ⟨k+1,by rw [blanks,List.replicate_succ]; exact congrArg (fun u => Tree.node ([] :: u.cols)) e⟩

private theorem blankMono : StrictMono blanks := by
  apply strictMono_nat_of_lt_succ
  intro n
  induction n with
  | zero => exact Forest.empty_lt (by decide +kernel)
  | succ n ih =>
    change Tree.cmp compare (blanks (n+1)) (blanks (n+1+1)) = .lt
    unfold blanks
    rw [List.replicate_succ (n := n+1), List.replicate_succ (n := n)]
    exact ih

private theorem blankLength (n : ℕ) : (pack (blanks n)).length = 3*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [blanks,List.replicate_succ]
    change (0 :: 0 :: 0 :: pack (blanks n)).length = _
    simp only [List.length_cons,ih]; omega

private theorem blankBelow {x : Forest} (h : IsStd x) (a : x < seed 1) : ∃ k, x = blanks k := by
  obtain ⟨n,y,e,l,_⟩ := Closure.cofinal h (std_inL (.seed 1)) a
  rw [seedOne] at e
  cases e
  exact below _ x l

private def mass (i : ℕ) := ((value i).map pack |>.getD []).length

private theorem mass_pr : Primrec mass := Primrec.list_length.comp
  (Primrec.option_getD.comp value_pr (Primrec.const []))

private theorem good (i j : ℕ) (e : follows i j) (h : prior i (zeroStep 1)) :
    prior j (zeroStep 1) ∧ mass j < mass i := by
  obtain ⟨x,y,hi,hj,ne,n,q⟩ := next_genuine e
  have sx := (represented _).mpr ⟨i,hi⟩
  have v := std_inL sx
  have l := expand_lt ne v.1 v.2.1 q
  have lt := (prior_iff hi (zeroStep_value 1)).mp h
  have ly := l.trans lt
  refine ⟨(prior_iff hj (zeroStep_value 1)).mpr ly,?_⟩
  obtain ⟨a,rfl⟩ := blankBelow sx lt
  obtain ⟨b,rfl⟩ := blankBelow (.expand n sx q) ly
  have t := blankMono.lt_iff_lt.mp l
  simp [mass,hi,hj,blankLength,t]

/-- These two instances require no graded recursion. The ranking starts
only after the first step, which may have unboundedly large output. -/
theorem Scan.small (s : R5UpperSeeds.Scan) {m : ℕ} (h : m ≤ 1) : s.Stops m := by
  have p : PrimrecPred (fun i => prior i (zeroStep 1)) :=
    (history_pr weak_pr 1).2.comp Primrec.id (Primrec.const _)
  apply s.ranked p mass_pr _ good
  intro j e
  obtain ⟨x,y,hi,hj,ne,n,q⟩ := next_genuine e
  have l : x = seed m := Option.some.inj (hi.symm.trans (zeroStep_value m))
  subst x
  have v := std_inL (.seed m)
  exact (prior_iff hj (zeroStep_value 1)).mpr
    (lt_of_lt_of_le (expand_lt ne v.1 v.2.1 q) (seed_strict.monotone h))

end R5UpperSeeds
