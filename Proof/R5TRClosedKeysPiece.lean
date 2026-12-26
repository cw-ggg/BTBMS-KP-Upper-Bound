import R5TRClosedKeysMode
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRClosedKeys
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open R5AdmissibleDomain Primitive R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRAlignment.Frame R5TRRegistration R5TRClock
open R5TRSplit (startAt total part)
open R5TRLastWord (trunk)
open R5UpperKernel (weakIndex weak_test)
open R4Validity (enc)
open TBMS.Native (Expr ExprLt)
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {X : Type} {Γ : Ctx M X}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {m : ℕ} {path : R5TRClock.Path m G}
  (f : Frame path R)
open R5TRClosed (pr_norm physicalAddr record firstPool pool)
open R5TRSplit (owner root body piece count raw)
open R5TRLastWord (cutRoot spliceRoot)
open R5TRSplit (lead source portion readCol leftEnd rightEnd)
open R5TRClosedList (Live)
variable {f} {s a i l r H c j k n : M.N} {q : M.R}

theorem sliceRoot (facts : Facts M) (u : l < r) (v : l < R5TRSplit.width R H) :
    part R H l r = cutRoot R (readCol R H l) R.zero (part R H (R.S l) r) := by
  have tr := transfer facts R (P:=fun B z =>
    let H := B.left z
    let l := B.left (B.right z)
    let r := B.right (B.right z)
    l < r → l < R5TRSplit.width B H → part B H l r = cutRoot B (readCol B H l) B.zero (part B H (B.S l) r))
    (by dsimp only; track_pr) (by
      intro z
      unfold part cutRoot readCol R5TRSplit.width
      action_std
      rw [encode_injective.eq_iff]
      intro u v
      apply R5TRClosedList.Native.eqCols
      rw [spliceRoot,portion,portion,TBMSY.Band.list_columns,TBMSY.Band.list_columns,TBMSY.Band.list_columns,
        List.drop_eq_getElem_cons (by rw [List.length_take]; exact lt_min u v),List.getElem_take]
      rw [List.getElem?_eq_getElem v,Option.getD_some,List.drop_zero]
      congr 1
      apply (TBMS.Native.columnCmp_eq_iff ..).mp
      rw [TBMS.Native.columnCmp,TBMS.Native.column_comparators,R5TRLastWord.entries,← TBMS.Native.column_comparators]
      exact (TBMS.Native.columnCmp_eq_iff ..).mpr rfl) (R.pair H (R.pair l r))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr u v

abbrev headCol (f : Frame path R) (s a i : M.N) := body R a (trunk R (f.p.stateAt s) a) i
abbrev addr (f : Frame path R) (s a i : M.N) := child R (f.p.stateAt s) a i
abbrev rest (f : Frame path R) (s a i : M.N) := trunk R (f.p.stateAt s) (addr f s a i)
abbrev block (f : Frame path R) (s a i : M.N) := remnant R (headCol f s a i) (rest f s a i)
abbrev groupAt (f : Frame path R) (s a i : M.N) := mode R (headCol f s a i)

theorem pieceEq (facts : Facts M) (h : Live f q s a i) :
    piece R a (trunk R (f.p.stateAt s) a) i = cutRoot R (headCol f s a i) R.zero (rest f s a i) := by
  obtain ⟨c,w,_⟩ := h.1.1
  have l := ((R5TRSplit.laws R facts _ _ _ i).1 h.2).1
  rw [rest,addr,child,(R5TRClosed.shape facts (f.p.valid s) a c i w).2 h.2]
  exact sliceRoot facts (((R5TRSplit.laws R facts _ _ _ _).1 h.2).2.2 (show i < R.S i by rw [R.s]; exact R.M.lt_next _)) l

theorem readAt (facts : Facts M) (h : Live f q s a i) :
    program pr_column R (R.pair (f.p.stateAt s) (addr f s a i)) = R.S (headCol f s a i) :=
  (R5TRClosed.physicalRead facts _ _ _ ((R5TRSplit.laws R facts _ _ _ i).1 h.2).1).1

theorem headEq (facts : Facts M) (h : Live f q s a i) :
    program R5TRSplit.pr_lead R (headCol f s a i) = owner R a :=
  ((R5TRSplit.laws R facts _ _ _ i).1 h.2).2.1

theorem headBound (facts : Facts M) (h : Live f q s a i) :
    R.zero < program R5TRSplit.pr_lead R (headCol f s a i) ∧
    ¬ program pr_number R (addr f s a i) < program R5TRSplit.pr_lead R (headCol f s a i) := by
  rw [headEq facts h]
  have lo (x) : R.zero < R.S x := by rw [R.s,R.z]; exact (R.M.zero _).trans_lt (R.M.lt_next _)
  refine ⟨lo _,?_⟩
  change ¬program pr_number R (physicalAddr R a (root R a _ i)) < _
  rw [addressNum facts]
  simpa only [R.left_pair,R.right_pair] using transfer facts R (P:=fun B z => ¬add B (B.left z) (B.right z) < B.left z) (by track_pr)
    (by intro z; unfold add; action_std; omega) (R.pair (owner R a) (root R a (trunk R (f.p.stateAt s) a) i))

variable {t b k : M.N}

theorem priority (facts : Facts M) (p : Live f q s a i) (r : Live f q t b k)
    (lt : (alphabet f q).lt (code f s a i) (code f t b k)) :
    let l := addr f s a i
    let y := addr f t b k
    groupAt f s a i < groupAt f t b k ∨ (groupAt f s a i = groupAt f t b k ∧
      (groupAt f s a i = R.zero → Before R (R5TRClosed.key R (f.p.stateAt s) l)
        (R5TRClosed.key R (f.p.stateAt t) y)) ∧
      Before R (norm R (program pr_number R l) (block f s a i))
        (norm R (program pr_number R y) (block f t b k))) := by
  have l := (nativeAt f _ _).mp lt
  rw [digit,digit,pieceEq facts p,pieceEq facts r] at l
  exact rule facts _ _ _ _ _ _ (headBound facts p).1 (headBound facts r).1
    (headBound facts p).2 (headBound facts r).2 l
end
end R5TRClosedKeys
