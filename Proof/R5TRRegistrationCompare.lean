import R5TRRegistrationFibre
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace R5TRRegistration
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5WCode Encodable Denumerable
open OmegaY.PTO.Gap.SetTree (Term pair_inj)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R)

open TBMS.Native

private theorem swapList {α : Type} (c : α → α → Ordering) (xs : List α)
    (h : ∀ x ∈ xs, ∀ y, c y x = (c x y).swap) (ys : List α) :
    lexRun (ys.map c) xs = (lexRun (xs.map c) ys).swap := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons a l ih =>
    cases ys with
    | nil => rfl
    | cons b t =>
      rw [List.map_cons,List.map_cons,lexRun,lexRun,h a (by simp),ih (fun x k => h x (by simp [k]))]
      cases c a b <;> rfl

mutual
  private theorem swapColumns (x : Expr) : ∀ a ∈ x.columns, ∀ b,
      columnCmp b a = (columnCmp a b).swap := by
    match x with
    | .nil => simp [Expr.columns]
    | .snoc x a =>
      simp only [Expr.columns,List.mem_append,List.mem_singleton]
      rintro c (p|rfl) d
      · exact swapColumns x c p d
      simp only [columnCmp,column_comparators]
      exact swapList _ _ (swapEntries c) _
  private theorem swapEntries (x : Column) : ∀ a ∈ x.entries, ∀ b,
      entryCmp b a = (entryCmp a b).swap := by
    match x with
    | .nil => simp [Column.entries]
    | .snoc x v h =>
      simp only [Column.entries,List.mem_append,List.mem_singleton]
      rintro a (p|rfl) ⟨w,k⟩
      · exact swapEntries x a p _
      rcases Nat.lt_trichotomy v w with t|rfl|t
      · simp [entryCmp,Nat.compare_eq_lt.mpr t,Nat.compare_eq_gt.mpr t]
      · simp only [entryCmp,show compare v v = .eq by simp,TBMS.Native.cmp,expr_comparators]
        exact swapList _ _ (swapColumns h) _
      simp [entryCmp,Nat.compare_eq_lt.mpr t,Nat.compare_eq_gt.mpr t]
end

theorem nativeTri (x y : Expr) : ExprLt x y ∨ x = y ∨ ExprLt y x := by
  have e : TBMS.Native.cmp y x = (TBMS.Native.cmp x y).swap := by
    simp only [TBMS.Native.cmp,expr_comparators]; exact swapList _ _ (swapColumns x) _
  unfold ExprLt
  rw [e,←cmp_eq_iff]
  cases cmp x y <;> simp

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (B : RawModel W)

def Before (x y : N) := program pr_cmpPair B (B.pair x y) =
  OmegaY.PTO.Sentence.num B.toRaw (encode Ordering.lt)

def Laws (x y z : N) := ¬Before B x x ∧ (Before B x y → Before B y z → Before B x z) ∧
  (Before B x y ∨ x = y ∨ Before B y x)
end

theorem laws (R : RawModel M.pred) (facts : Facts M) (x y z : M.N) : Laws R x y z := by
  have tr := transfer facts R (P:=fun B t => Laws B (B.left t) (B.left (B.right t))
      (B.right (B.right t))) (by unfold Laws Before; track_pr) (by
    intro t
    unfold Laws Before
    track_std
    simp only [encode_injective.eq_iff]
    let a := ofNat Expr (U.left t)
    let b := ofNat Expr (U.left (U.right t))
    let c := ofNat Expr (U.right (U.right t))
    refine ⟨irrefl (r:=ExprLt) a,IsTrans.trans (r:=ExprLt) a b c,?_⟩
    rcases nativeTri a b with h|h|h
    · exact .inl h
    · exact .inr (.inl (by simpa only [a,b,encode_ofNat] using congrArg encode h))
    exact .inr (.inr h)) (R.pair x (R.pair y z))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr

/- This is the raw comparison of attached heights before rebasing. -/
def NativeLt (R : RawModel M.pred) (G : Ground M) (x y : M.R) :=
  ∃ a b, x = G.numeral a ∧ y = G.numeral b ∧ Before R a b

include f in
theorem nativeLow : Binary (M:=M) (NativeLt R G) := by
  intro _ _ _ _ x y
  refine exN ?_
  intro _ _ _ p _ a
  refine exN ?_
  intro _ _ _ q _ b
  have l := p.trans q
  have i := num (q.num a)
  refine ((real (l.real x)).eq (i.numeral G)).and
    (((real (l.real y)).eq ((num b).numeral G)).and ?_)
  unfold Before
  rw [←f.p.pack]
  exact (appLow (R:=R) (program_pr pr_cmpPair) (i.pair G (num b))).eq (Local.Num.const _)

def nativeCmp := (binary_family G (nativeLow f)).choose

theorem nativeAt (a b : M.N) :
    G.edge (nativeCmp f) (G.numeral a) (G.numeral b) ↔ Before R a b := by
  rw [nativeCmp,(binary_family G (nativeLow f)).choose_spec]
  refine ⟨?_,fun h => ⟨a,b,rfl,rfl,h⟩⟩
  rintro ⟨x,y,u,v,h⟩
  rwa [G.numeral_inj u,G.numeral_inj v]

theorem rowLength (facts : Facts M) {s b c j k H : M.N}
    (col : program pr_column R (R.pair (f.p.stateAt s) b) = R.S c) (h : f.At s b j k H) :
    M.pred lessIndex j (program pr_count R c) := by
  have u := Raw.PR.id.left.left
  have v := Raw.PR.id.left.right
  have t := transfer facts R ((((program_pr pr_rAt).comp
    (((program_pr pr_entries).comp u).pair v)).eq Raw.PR.id.right.succ).imp
    (v.lt ((program_pr pr_count).comp u))) (by
      intro x
      action_std
      rw [some_iff]
      intro a
      exact List.getElem?_eq_some_iff.mp a |>.choose)
    (R.pair (R.pair c j) (R.pair k H))
  simp only [R.left_pair,R.right_pair] at t
  rw [R.less]
  exact t ((slot_of_column R facts col j).symm.trans h)

end
end R5TRRegistration
