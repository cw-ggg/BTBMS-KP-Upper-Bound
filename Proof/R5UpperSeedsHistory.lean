import R5UpperSeedsModel

/-! True steps append an index to a valid history. Only comparison
counterexamples have to be minimal histories. -/
set_option autoImplicit false
namespace R5UpperSeeds
open R5AdmissibleDomain
open R4Forest.Histories (value represented)
open BTBMS BTBMS.Scan BTBMS.Closure Encodable
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration
open GapStudy.ThreeSort.Arithmetic.Primitive OmegaY.PTO.Sentence
open Nat.Partrec (Code)

private def parse (i : ℕ) := (decode (α := ℕ × List ℕ) i).getD (0,[])

def extend (i n : ℕ) := encode ((parse i).1,(parse i).2 ++ [n])

def appendOne (i j : ℕ) := j = extend i ((parse j).2.getLast?.getD 0)

def follows (i j : ℕ) := weak i i ∧ weak j j ∧ appendOne i j

open Primrec in
theorem appendOne_pr : PrimrecRel appendOne := by
    have p : Primrec parse := option_getD.comp Primrec.decode (const (0,[]))
    have e : Primrec₂ extend := .mk (Primrec.encode.comp ((fst.comp (p.comp fst)).pair
      (list_append.comp (snd.comp (p.comp fst)) (list_cons.comp snd (const [])))))
    exact Primrec.eq.comp snd
      (e.comp fst (option_getD.comp (GapStudy.History.PR.last.comp
        (snd.comp (p.comp snd))) (const 0)))

theorem extend_value {i : ℕ} {x : Forest} (h : value i = some x) (n : ℕ) :
    value (extend i n) = paperOp x n := by
  simp [value] at h
  simp [value,extend,parse,List.foldlM_append,h]

theorem next_extend {i : ℕ} {x y : Forest} {n : ℕ}
    (hi : value i = some x) (h : value (extend i n) = some y) : follows i (extend i n) := by
  refine ⟨(weak_iff hi hi).mpr le_rfl,(weak_iff h h).mpr le_rfl,?_⟩
  have q : (parse (extend i n)).2.getLast? = some n := by simp [parse,extend]
  rw [appendOne,q]; rfl

theorem next_genuine {i j : ℕ} (a : follows i j) :
    ∃ x y, value i = some x ∧ value j = some y ∧ genuine y x := by
  obtain ⟨⟨x,_,hi,_,_⟩,⟨y,_,hj,_,_⟩,e⟩ := a
  let n := (parse j).2.getLast?.getD 0
  have h : paperOp x n = some y := (extend_value hi n).symm.trans ((congrArg value e.symm).trans hj)
  have ne : x ≠ Tree.empty := by
    intro u; subst x
    change none = some y at h
    contradiction
  have v := std_inL ((represented _).mpr ⟨i,hi⟩)
  exact ⟨x,y,hi,hj,ne,n,(expand_eq_paperOp ne v.1 v.2.1 n).trans h⟩

theorem next_native {i j : ℕ} (a : follows i j) :
    ∃ x y, value i = some x ∧ value j = some y ∧
      TBMSY.BTBMS.NER.Raw.Step (R4Validity.enc y) (R4Validity.enc x) := by
  obtain ⟨x,y,hi,hj,ne,n,h⟩ := next_genuine a
  have v := std_inL ((represented _).mpr ⟨i,hi⟩)
  refine ⟨x,y,hi,hj,?_,n,?_⟩
  · exact fun l => ne (R4Validity.enc_injective (l.trans R4Validity.enc_empty.symm))
  rw [R4Validity.fs_eq v,h]; rfl

theorem cofinal {x y z : ℕ} (r : prior x y) (w : weak y z) :
    ∃ t, follows z t ∧ weak x t := by
  obtain ⟨a,b,hx,hy,_⟩ := r.1
  obtain ⟨_,d,_,hz,_⟩ := id w
  have l := lt_of_lt_of_le ((prior_iff hx hy).mp r) ((weak_iff hy hz).mp w)
  have v := std_inL ((represented _).mpr ⟨z,hz⟩)
  obtain ⟨n,f,h,k,_⟩ := Closure.cofinal ((represented _).mpr ⟨x,hx⟩) v l
  have ne : d ≠ Tree.empty := fun e => not_le.mpr l (e.symm ▸ empty_le_forest a)
  have q : value (extend z n) = some f := by
    rw [extend_value hz,←expand_eq_paperOp ne v.1 v.2.1,h]
  exact ⟨_,next_extend hz q,(weak_iff hx q).mpr k⟩

/-- A single bound for every triple tested by the guard. -/
theorem uniform (i : ℕ) : ∃ b, ∀ x ≤ i, ∀ y ≤ i, ∀ z ≤ i,
    prior x y → weak y z → ∃ t, t < b ∧ follows z t ∧ weak x t := by
  let A := Fin (i+1) × Fin (i+1) × Fin (i+1)
  have ex (a : A) : ∃ t, prior a.1 a.2.1 → weak a.2.1 a.2.2 → follows a.2.2 t ∧ weak a.1 t := by
    by_cases h : prior a.1 a.2.1 ∧ weak a.2.1 a.2.2
    · obtain ⟨t,p⟩ := cofinal h.1 h.2
      exact ⟨t,fun _ _ => p⟩
    exact ⟨0,fun l w => (h ⟨l,w⟩).elim⟩
  choose t ht using ex
  obtain ⟨b,u⟩ := (Set.finite_range t).bddAbove
  refine ⟨b+1,?_⟩
  intro x hx y hy z hz r w
  let a : A := (⟨x,by omega⟩,⟨y,by omega⟩,⟨z,by omega⟩)
  exact ⟨t a,Nat.lt_succ_of_le (u ⟨a,rfl⟩),ht a r w⟩

end R5UpperSeeds
