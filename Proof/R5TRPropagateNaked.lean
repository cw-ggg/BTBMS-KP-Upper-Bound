import R5TRTrack
import R5TRAlignment

/-! The actual native cursor on every grade-zero query, including internal
lengths. The endpoint is the first positive slot, or the row length. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TRPropagate
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Arithmetic OmegaY.PTO.Sentence
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment
open Primrec (fst snd const)
open TBMSY.BTBMS.NER.Raw (retain)
open scoped R5KProgram
noncomputable section

def zeros (l : List Entry) := l.foldr (fun e n => if e.2 = Expr.nil then n+1 else 0) 0

theorem pr_zeros : Primrec (fun c : Column => zeros c.entries) := by
  exact Primrec.list_foldr (h:=fun _ (p : Entry × ℕ) => if p.1.2 = Expr.nil then p.2+1 else 0)
    pr_entries (const 0) (.mk (Primrec.ite
      (Primrec.eq.comp (snd.comp (fst.comp snd)) (const Expr.nil))
      (Primrec.succ.comp (snd.comp snd)) (const 0)))

theorem pr_query : Primrec (fun n : ℕ => List.replicate n ((0,Expr.nil) : Entry)) := by
  refine (Primrec.nat_rec' (h := fun _ (b : ℕ × List Entry) => (0,Expr.nil) :: b.2)
    Primrec.id (const []) (.mk (Primrec.list_cons.comp (const _) (snd.comp snd)))).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ]; exact congrArg (List.cons _) ih

theorem native (r d : ℕ) (l : List Entry) (n : ℕ) :
    retain r d l (List.replicate n (0,Expr.nil)) = l.drop (min n (zeros l)) := by
  induction n generalizing l with
  | zero => cases l <;> simp [retain]
  | succ n ih =>
    rw [List.replicate_succ]
    cases l with
    | nil => rw [retain]; simp
    | cons e l =>
      obtain ⟨p,_|⟨b,c⟩⟩ := e
      · rw [retain]
        change retain r d l (List.replicate n _) = _
        rw [ih]
        simp [zeros,Nat.succ_min_succ]
      have gt : TBMS.Native.cmp (TBMSY.BTBMS.NER.Raw.raise r d (b.snoc c)) .nil = .gt := by
        rw [TBMS.Native.cmp,expr_comparators,TBMSY.BTBMS.NER.Raw.raised_columns,Expr.columns,Expr.columns]
        cases b.columns <;> rfl
      rw [retain,gt]; simp only [ih]
      simp [zeros]

theorem profile (l : List Entry) :
    (∀ k, k < zeros l → l[k]?.map Prod.snd = some Expr.nil) ∧
      l[zeros l]?.map Prod.snd ≠ some Expr.nil ∧ zeros l ≤ l.length := by
  induction l with
  | nil => simp [zeros]
  | cons e l ih =>
    by_cases h : e.2 = Expr.nil
    · have eq : zeros (e :: l) = zeros l + 1 := by simp [zeros,h]
      rw [eq]; refine ⟨?_,by simpa using ih.2.1,by simpa using ih.2.2⟩
      rintro (_|k) b
      · simp [h]
      simpa using ih.1 k (Nat.lt_of_succ_lt_succ b)
    simp [zeros,h]

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)
abbrev limit (c : N) := program pr_zeros R c
abbrev entry (c k : N) := program pr_rAt R (R.pair (program pr_entries R c) k)
abbrev rest (r d c n : N) := cursor R r d (program pr_entries R c) (program pr_query R n)

def Motion (r d c n : N) :=
  let l := limit R c
  let row := program pr_entries R c
  let atN := rest R r d c n
  let cutAt := fun j => program pr_drop R (R.pair j row)
  (n < l → atN = cutAt n) ∧ (¬n < l → atN = cutAt l) ∧
  program pr_first R (cutAt n) = entry R c n ∧
  rest R R.zero R.zero c (R.S R.zero) = program pr_cut R c ∧
  (l < program pr_count R c ∨ l = program pr_count R c)
end

variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)

theorem motion (facts : Facts M) (r d c n : M.N) : Motion R r d c n := by
  have t := transfer facts R (P:=fun B z => Motion B (B.left z) (B.left (B.right z))
    (B.left (B.right (B.right z))) (B.right (B.right (B.right z))))
    (by unfold Motion; track_pr) (by
      intro z
      unfold Motion
      simp only [limit,entry,rest,cursor]
      action_std
      simp only [List.head?_drop]
      refine ⟨fun h => ?_,fun h => ?_,trivial,rfl,?_⟩
      · rw [native,min_eq_left h.le]
      · rw [native,min_eq_right (le_of_not_gt h)]
      exact lt_or_eq_of_le (profile _).2.2)
    (R.pair r (R.pair d (R.pair c n)))
  simp only [R.left_pair,R.right_pair] at t
  exact t

section
variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)

theorem emptyIff (facts : Facts M) (c n p H : M.N)
    (h : entry R c n = R.S (R.pair p H)) :
    (n < limit R c → H = R.zero) ∧ (n = limit R c → H ≠ R.zero) := by
  let a := Raw.PR.id.left
  let b := Raw.PR.id.right
  let j := a.right
  let l := (program_pr pr_zeros).comp a.left
  have t := transfer facts R
    ((((program_pr pr_rAt).comp (((program_pr pr_entries).comp a.left).pair j)).eq b.succ).imp
      (((j.lt l).imp (b.right.eq Raw.PR.zero)).and ((j.eq l).imp (b.right.eq Raw.PR.zero).neg)))
    (by
      intro z
      action_std
      rw [some_iff,unpair (α:=ℕ) (β:=Expr)]; simp only [ofNat_nat]
      intro e
      have q := profile (ofNat Column (U.left (U.left z))).entries
      rw [expr_nil]
      constructor
      · intro h
        have f := q.1 _ h
        rw [e] at f
        exact Option.some.inj f
      intro h g
      exact q.2.1 (by rw [←h,e,g]; rfl)) (R.pair (R.pair c n) (R.pair p H))
  simp only [R.left_pair,R.right_pair] at t
  exact t h

def index (c n : M.N) := min n (limit R c)

theorem suffix (facts : Facts M) (r d c n : M.N) :
    rest R r d c n = program pr_drop R (R.pair (index R c n) (program pr_entries R c)) ∧
    program pr_first R (rest R r d c n) = entry R c (index R c n) := by
  have t := motion R facts r d c n
  have e : rest R r d c n = program pr_drop R (R.pair (index R c n) (program pr_entries R c)) := by
    unfold index
    by_cases h : n < limit R c
    · rw [min_eq_left h.le]; exact t.1 h
    rw [min_eq_right (le_of_not_gt h)]; exact t.2.1 h
  exact ⟨e,by rw [e]; exact (motion R facts r d c (index R c n)).2.2.1⟩

theorem starts (facts : Facts M) (c : M.N) : index R c (R.S R.zero) = program pr_skip R c := by
  have t := transfer facts R (P:=fun B x =>
    (B.S B.zero < limit B x → program pr_skip B x = B.S B.zero) ∧
    (¬B.S B.zero < limit B x → program pr_skip B x = limit B x)) (by track_pr) (by
    intro x
    simp only [limit,program_std,skip,encode_nat,zero_std,succ_std]
    cases (ofNat Column x).entries with
    | nil => simp [zeros]
    | cons e l => by_cases h : e.2 = Expr.nil <;> simp [zeros,h]) c
  unfold index
  by_cases h : R.S R.zero < limit R c
  · rw [min_eq_left h.le]; exact (t.1 h).symm
  rw [min_eq_right (le_of_not_gt h)]; exact (t.2 h).symm

theorem step (facts : Facts M) {c n p H : M.N}
    (h : entry R c (index R c n) = R.S (R.pair p H)) :
    (H = R.zero ∧ index R c (R.S n) = R.S (index R c n)) ∨
      (H ≠ R.zero ∧ index R c (R.S n) = index R c n) := by
  have t := emptyIff R facts _ _ _ _ h
  unfold index at *
  by_cases l : n < limit R c
  · have u := (R.M.next _ _).mpr l
    rw [←R.s] at u
    rw [min_eq_left l.le] at *
    exact .inl ⟨t.1 l,min_eq_left u⟩
  have v := le_of_not_gt l
  have w : n < R.S n := by rw [R.s]; exact (R.M.next _ _).mp le_rfl
  rw [min_eq_right v] at *
  exact .inr ⟨t.2 rfl,min_eq_right (v.trans w.le)⟩

end
end
end R5TRPropagate
