import R5KClosureReviewLaws

/-! 支持任意内部层号的归纳。序和与原 R5KClosureProof 使用同一最小主键论证。 -/
set_option autoImplicit false
namespace R5KClosureReview
open OneY.PairPTO OneY.PairPTO.ACA Geo Second OneY.PairPTO.Calibration R5KClosure
open OmegaY.PTO.Gap Thin Reduct GapStudy.Separation
variable {N : Type} [Nonempty N] {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}
variable (B C : Presentation) (c : PrimrecRel C.lt)

theorem all_slices (m : ModelOf paBase W D) (t : ModelOf numberTruth W D)
    (base : Induct D (W (indexOf B.index))) (layer : Induct D (W (indexOf C.index))) (A : Raw W)
    (ad : D (fun k => Induct D (slice A (idx B C c) k))) :
    ∀ k, Induct D (slice A (idx B C c) k) := by
  apply layer _ ad
  intro k ih Y hy prog
  obtain ⟨O,ord,z,s,pred,_⟩ := m.pa
  obtain ⟨o,zero,R,eq⟩ := RawModel.of_raw O ord z s pred (m.ti_with hy)
  obtain ⟨f,u⟩ := R5KClosureReview.transfer B C c R (t.transfer Y)
  have d : Ad R.M Y := by rw [Ad,eq];exact Definable.predicate _ _
  rw [same_slice A R.toRaw] at prog
  suffices TI R.M (GuardKB.Lt (W f k) (Raw.len R) (Raw.digit R)) from
    this Y d (fun i g => prog i fun j e => g j (u.kb k j i e))
  have asTI {L} (a : Induct D L) : TI R.M L := by
    intro Z hz
    rw [Ad,eq] at hz
    exact a Z (m.closed hy hz)
  have v : Ad R.M (W f k) := R.relation f (R.M.K k) R.M.idFn
  apply kb_induction R v (fun x hx i => u.edge k x i hx)
  apply branch_ti R (asTI base)
  intro j l
  have b := ih j l
  rw [same_slice A R.toRaw] at b
  exact asTI b

theorem combine (m : ModelOf paBase W D) (t : ModelOf numberTruth W D)
    (h : ∀ (R : Raw W) k, Induct D (slice R (idx B C c) k)) : Induct D (W (idx B C c)) := by
  intro Y hy step x
  obtain ⟨O,ord,z,s,pred,_⟩ := m.pa
  obtain ⟨o,zero,R,eq⟩ := RawModel.of_raw O ord z s pred (m.ti_with hy)
  obtain ⟨_,loc⟩ := R5KClosureReview.transfer B C c R (t.transfer Y)
  have d : Ad R.M Y := by rw [Ad,eq];exact Definable.predicate _ _
  have test : Ad R.M (fun k => ∃ i, ¬ Y (R.pair k i)) := by
    rw [R.p]
    exact R.M.ex (p:=fun k i => ¬Y (R.M.pair k i)) (fun u v => d.neg.subst (u.pair v))
  by_contra bad
  obtain ⟨k,⟨i,w⟩,least⟩ := R.M.least test ⟨R.left x,R.right x,by rwa [R.pair_unpair]⟩
  have part : Ad R.M (fun i => Y (R.pair k i)) := by
    rw [R.p];exact d.subst ((R.M.K k).pair R.M.idFn)
  apply w
  rw [Ad,eq] at part
  refine h R.toRaw k _ (m.closed hy part) ?_ i
  intro a ih
  apply step
  intro y l
  have u := not_lt.mp (loc.primary _ _ l)
  rw [R.left_pair] at u
  rcases lt_or_eq_of_le u with u|u
  · by_contra none
    exact u.not_ge (least (R.left y) ⟨R.right y,by rwa [R.pair_unpair]⟩)
  · have v : R.pair k (R.right y) = y := by rw [← u,R.pair_unpair]
    exact v ▸ ih (R.right y) (by unfold slice;rw [v];exact l)

theorem arithmetic (b : R5KZero.Arithmetic B) (l : R5KZero.Arithmetic C) :
    R5KZero.Arithmetic (R5KClosureReview.program B C c) := by
  intro U _ V hyp H t
  obtain ⟨_,g⟩ := Bare.named H
  letI : Nonempty (Num V) := g.frame.sorts.num
  have m := Bare.Reglue.arithmetic H
  exact combine B C c m t (fun R => all_slices B C c m t (b hyp H t) (l hyp H t) R (levels H hyp R _))

theorem full_arithmetic (Q : Declared.Order) (p : Bare.proves Schema.KNamed Q) :
    R5KZero.Arithmetic Q.full := by
  intro U _ V hyp H t
  obtain ⟨_,g⟩ := Bare.named H
  letI : Nonempty (Num V) := g.frame.sorts.num
  have a := (Bare.proof_iff (fun _ h => Schema.marked_first h) Q).mp ((Schema.same_wo Q).mp p) V hyp
  have u := (Bare.valid_wo H Q).mp a
  rw [Q.agreement (t.transfer (fun _ => False))]
  exact Declared.induction (Bare.Reglue.arithmetic H) u.2

/-- 两份输入可相同。只有第二份负责给出可迭代的层序。 -/
theorem protected_sum (Q A : Declared.Order) (p : Bare.proves Schema.KNamed Q)
    (q : Bare.proves Schema.KNamed A) :
    ∃ T : Presentation, NoSearch T.index ∧ Bare.proves Schema.KNamed (Declared.ofFull T) ∧
      (R5KClosureReview.program Q.full (whole A.full) (sum_pr A.full)).otp < T.otp :=
  R5KZero.guarded (primitive _ _ _) (arithmetic _ _ _ (full_arithmetic _ p) (R5KClosure.arithmetic _ q))
end R5KClosureReview
