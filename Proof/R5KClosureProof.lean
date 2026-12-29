import R5KClosureLevel

/-! Internal induction over all levels followed by the rooted arithmetic
protection of R5KZero. The sum argument follows R5KZeroStrict. -/
set_option autoImplicit false
namespace R5KClosure
open OneY.PairPTO OneY.PairPTO.ACA Geo Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap Thin Reduct GapStudy.Separation
variable {N : Type} [Nonempty N] {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

omit [Nonempty N] in
theorem same_slice (A R : Raw W) (s : ℕ) (k : N) : slice A s k = slice R s k := by
  have p : A.pair = R.pair := by
    funext i j
    have a := (R.fst_graph (A.pair i j) i).mp
      ((A.fst_graph _ _).mpr (A.left_pair _ _).symm)
    have b := (R.snd_graph (A.pair i j) j).mp
      ((A.snd_graph _ _).mpr (A.right_pair _ _).symm)
    exact ((congrArg₂ R.pair a b).trans (R.pair_unpair _)).symm
  unfold slice
  rw [p]

variable (B : Presentation)

theorem all_slices (m : ModelOf paBase W D) (t : ModelOf numberTruth W D)
    (base : Induct D (W (indexOf B.index))) (A : Raw W)
    (ad : D (fun k => Induct D (slice A (index B) k))) :
    ∀ k, Induct D (slice A (index B) k) := by
  apply m.ti _ ad
  intro k ih Y hy prog
  obtain ⟨O,ord,z,s,pred,_⟩ := m.pa
  obtain ⟨o,zero,R,eq⟩ := RawModel.of_raw O ord z s pred (m.ti_with hy)
  obtain ⟨f,u⟩ := transfer B R (t.transfer Y)
  have d : Ad R.M Y := by rw [Ad,eq];exact Definable.predicate _ _
  rw [same_slice A R.toRaw] at prog
  suffices TI R.M (GuardKB.Lt (W f k) (Raw.len R) (Raw.digit R)) from
    this Y d (fun i g => prog i fun j e => g j (u.kb k j i e))
  have asTI {L} (a : Induct D L) : TI R.M L := by
    intro Z hz
    rw [Ad,eq] at hz
    exact a Z (m.closed hy hz)
  have v : Ad R.M (W f k) := R.relation f (R.M.K k) R.M.idFn
  rcases pred k with l|⟨j,l⟩
  · have e : k = R.zero := (R.zero_graph k k).mp ((O.zero_graph _ _).mpr l)
    rw [e] at v ⊢
    exact kb_induction R v (fun x hx i => u.base x i hx) (asTI base)
  · have e : k = R.S j := (R.succ_graph j k).mp ((O.succ_graph _ _).mpr l.symm)
    rw [e] at v ⊢
    have q := ih j (by rw [R.less,e,R.s];exact R.M.lt_next _)
    rw [same_slice A R.toRaw] at q
    exact kb_induction R v (fun x hx i => u.next j x i hx) (asTI q)

theorem combine (m : ModelOf paBase W D) (t : ModelOf numberTruth W D)
    (h : ∀ (R : Raw W) k, Induct D (slice R (index B) k)) : Induct D (W (index B)) := by
  intro Y hy step x
  obtain ⟨O,ord,z,s,pred,_⟩ := m.pa
  obtain ⟨o,zero,R,eq⟩ := RawModel.of_raw O ord z s pred (m.ti_with hy)
  obtain ⟨_,loc⟩ := transfer B R (t.transfer Y)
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

variable (Q : Declared.Order)

theorem arithmetic (p : Bare.proves Schema.KNamed Q) : R5KZero.Arithmetic (whole Q.full) := by
  intro U _ V hyp H t
  obtain ⟨_,g⟩ := Bare.named H
  letI : Nonempty (Num V) := g.frame.sorts.num
  have m := Bare.Reglue.arithmetic H
  have a := (Bare.proof_iff (fun _ h => Schema.marked_first h) Q).mp ((Schema.same_wo Q).mp p) V hyp
  have u := (Bare.valid_wo H Q).mp a
  have base : Induct (Reals V) (Eliminate.relation H (indexOf Q.full.index)) := by
    rw [Q.agreement (t.transfer (fun _ => False))]
    exact Declared.induction m u.2
  exact combine Q.full m t (fun R => all_slices Q.full m t base R (levels H hyp R _))

theorem witness (p : Bare.proves Schema.KNamed Q) :
    ∃ T : Presentation, NoSearch T.index ∧ Bare.proves Schema.KNamed (Declared.ofFull T) ∧
      epsilonAbove Q.otp < T.otp := by
  obtain ⟨T,r,q,h⟩ := R5KZero.guarded (primitive Q.full) (arithmetic Q p)
  have l := epsilonAbove_le (Q.bound.trans_lt (epsilonAbove_lt _)) (epsilonAbove_fixed _)
  exact ⟨T,r,q,l.trans_lt ((dominates Q.full).trans_lt h)⟩
end R5KClosure
