import R5KStrictAudit
set_option autoImplicit false
noncomputable section
namespace R5KBandsAudit.Power
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA Geo Second Raw Transfer
open OmegaY.PTO Gap Thin Reduct GapStudy.Separation Ordinal R5KZero
variable {A B : Presentation}

def product (A : Presentation) (x y : ℕ) := sum x.unpair.1 y.unpair.1 ∨
  x.unpair.1 = y.unpair.1 ∧ A.lt x.unpair.2 y.unpair.2

def split (A : Presentation) : product A ≃r Prod.Lex sum A.lt where
  toEquiv := Nat.pairEquiv.symm
  map_rel_iff' := Prod.lex_def

theorem times (A : Presentation) (p : PrimrecRel A.lt) :
    ∃ B : Presentation, B.lt = product A ∧ PrimrecRel B.lt ∧ NoSearch B.index ∧
      B.otp = A.otp * omegaType := by
  letI := A.wo
  letI : IsWellOrder ℕ (product A) := (split A).toRelEmbedding.isWellOrder
  have d : PrimrecRel (product A) := by
    have a := Primrec.unpair.comp (Primrec.fst : Primrec (fun z : ℕ × ℕ => z.1))
    have b := Primrec.unpair.comp (Primrec.snd : Primrec (fun z : ℕ × ℕ => z.2))
    have x := Primrec.fst.comp a
    have y := Primrec.fst.comp b
    exact (sum_pr.comp x y).or ((Primrec.eq.comp x y).and (p.comp (Primrec.snd.comp a) (Primrec.snd.comp b)))
  let B := Presentation.family (fun _ => product A)
    (d.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)) (fun _ => inferInstance) 0
  refine ⟨B,rfl,d,Presentation.family_noSearch _ _ _ _,?_⟩
  change type (product A) = type A.lt * omegaType
  rw [type_eq.mpr ⟨split A⟩,type_prod_lex,sum_exact]

variable {N : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

/-- 只在数论真理模型中传递配对公式。 -/
theorem read (e : B.lt = product A) {P : N → Prop} (h : Transfer standard W P)
    (R : Raw W) {x y : N} (l : W (indexOf B.index) x y) :
    W (indexOf whole.index) (R.left x) (R.left y) ∨
      R.left x = R.left y ∧ W (indexOf A.index) (R.right x) (R.right y) := by
  let f := arr (.rel (indexOf B.index) 0 1) (arr (.rel fstIndex 0 2)
    (arr (.rel fstIndex 1 3) (arr (.rel sndIndex 0 4) (arr (.rel sndIndex 1 5)
      (alt (.rel (indexOf whole.index) 2 3) (.and (.eq 2 3) (.rel (indexOf A.index) 4 5)))))))
  have t : ∀ ρ, f.Real standard (fun _ => False) ρ := by
    intro ρ
    simp only [f,real_arr,Transfer.real_alt,Fml.Real,standard_order,Raw.standardModel.fst_graph,
      Raw.standardModel.snd_graph,e]
    intro m a b c d
    rw [a,b,c,d]
    exact m
  let ρ : ℕ → N := fun i => if i = 0 then x else if i = 1 then y else if i = 2 then R.left x
    else if i = 3 then R.left y else if i = 4 then R.right x else R.right y
  have v := h.truth f (by simp [f,arr,Transfer.alt,Fml.Pure]) t ρ
  simp only [f,real_arr,Transfer.real_alt,Fml.Real,R.fst_graph,R.snd_graph] at v
  exact v l rfl rfl rfl rfl

theorem product_ti [Nonempty N] (m : ModelOf numberTruth W D) (e : B.lt = product A)
    (p : Induct D (W (indexOf whole.index))) (q : Induct D (W (indexOf A.index))) :
    Induct D (W (indexOf B.index)) := by
  intro Y hy step x
  obtain ⟨S,ord,z,s,pred⟩ := (Sentence.raw_of_truth m).raw
  obtain ⟨o,zero,R,eq⟩ := RawModel.of_raw S ord z s pred (m.ti_with hy)
  have d : Ad R.M Y := by rw [Ad,eq]; exact Definable.predicate _ _
  have test : Ad R.M (fun k => ∃ i, ¬ Y (R.pair k i)) := by
    rw [R.p]
    exact R.M.ex (p:=fun k i => ¬Y (R.M.pair k i)) (fun u v => d.neg.subst (u.pair v))
  have all : ∀ k, ¬ ∃ i, ¬ Y (R.pair k i) := by
    have all := test.neg
    rw [Ad,eq] at all
    apply p _ (m.closed hy all)
    rintro k ih ⟨i,fail⟩
    have part : Ad R.M (fun a => Y (R.pair k a)) := by
      rw [R.p]; exact d.subst ((R.M.K k).pair R.M.idFn)
    rw [Ad,eq] at part
    refine fail (q _ (m.closed hy part) ?_ i)
    intro a prev
    apply step
    intro y l
    have u := read e (m.transfer Y) R.toRaw l
    rw [R.left_pair,R.right_pair] at u
    rcases u with b|⟨b,c⟩
    · by_contra bad
      exact ih _ b ⟨R.right y,by rwa [R.pair_unpair]⟩
    have v : R.pair k (R.right y) = y := by rw [← b,R.pair_unpair]
    exact v ▸ prev _ c
  by_contra bad
  exact all (R.left x) ⟨R.right x,by rwa [R.pair_unpair]⟩

theorem arithmetic (n : ℕ) : ∃ A : Presentation, PrimrecRel A.lt ∧ NoSearch A.index ∧
    A.otp = omegaType ^ (n+1) ∧ Arithmetic A := by
  have base : Arithmetic whole := by
    intro U _ V m H r
    obtain ⟨_,g⟩ := Bare.named H
    letI : Nonempty (Num V) := g.frame.sorts.num
    exact sum_induction r (R5KStrictFinal.reflection m H r)
  induction n with
  | zero => exact ⟨whole,sum_pr,primitive,by simpa using exact_type,base⟩
  | succ n ih =>
    obtain ⟨A,p,_,a,t⟩ := ih
    obtain ⟨B,e,r,k,b⟩ := times A p
    refine ⟨B,r,k,by rw [b,a,pow_succ _ (n+1)],?_⟩
    intro U _ V m H d
    obtain ⟨_,g⟩ := Bare.named H
    letI : Nonempty (Num V) := g.frame.sorts.num
    exact product_ti d e (base m H d) (t m H d)

theorem host (n : ℕ) : ∃ B : Presentation, NoSearch B.index ∧
    Bare.proves Schema.KNamed (Declared.ofFull B) ∧ omegaType ^ (n+1) < B.otp ∧
      B.otp < Bare.pto Schema.KNamed := by
  obtain ⟨A,_,s,e,d⟩ := arithmetic n
  obtain ⟨B,t,h,l⟩ := guarded s d
  exact ⟨B,t,h,e.symm.trans_lt l,R5KStrictAudit.below_norm t h⟩
#print axioms host
end R5KBandsAudit.Power
