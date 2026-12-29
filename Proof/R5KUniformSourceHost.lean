import R5KUniformSourceStage

/-! 原行不改码的递归宿主。补关系用反向半判定和线性得到。 -/
set_option autoImplicit false
noncomputable section
namespace R5KUniformSource
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OmegaY.PTO.Gap
open R5KSeedSource R5KFullRoute Ordinal
open scoped Classical

variable {P : ℕ → Prop}

theorem guard {X : Type} [Primcodable X] {p q : X → Prop} (a : ComputablePred p)
    (b : REPred q) (v : Prop) : REPred (fun x => if p x then q x else v) := by
  have c : REPred (fun _ : X => v) := (show ComputablePred (fun _ : X => v) from
    ⟨fun _ => inferInstance,Computable.const _⟩).to_re
  unfold REPred at *
  apply (Partrec.cond a.decide b c).of_eq
  intro x
  apply Part.ext; intro u; by_cases e : p x <;> simp [e,Part.mem_assert_iff]

theorem edges {p : ℕ → Prop} {r : ℕ} (d : ComputablePred p)
    (h : IsWellOrder {i // p i} (fun x y => standard r x.val y.val)) :
    ComputablePred (fun z : ℕ × ℕ => p z.1 ∧ p z.2 ∧ standard r z.1 z.2) := by
  letI := h
  let a := fun z : ℕ × ℕ => p z.1 ∧ p z.2 ∧ z.1 ≠ z.2
  have b : ComputablePred a := by
    apply Computable.computablePred
    apply (((cross d d).decide).cond ((Primrec.eq.comp Primrec.fst Primrec.snd).computablePred.not.decide)
      (Computable.const false)).of_eq
    intro z; rw [Bool.eq_iff_iff]; simp [a,and_assoc]
  have f : REPred (fun z : ℕ × ℕ => standard r z.1 z.2) :=
    standard_re.comp ((Computable.const r).pair (Computable.fst.pair Computable.snd))
  have g : REPred (fun z : ℕ × ℕ => standard r z.2 z.1) :=
    standard_re.comp ((Computable.const r).pair (Computable.snd.pair Computable.fst))
  rw [ComputablePred.computable_iff_re_compl_re]
  let BeforeTmp := fun x y : {i // p i} => standard r x.val y.val
  have e (x y : ℕ) (px : p x) (py : p y) (l : x ≠ y) :
      standard r y x ↔ ¬standard r x y :=
    ⟨fun t u => h.wf.irrefl.irrefl ⟨x,px⟩ ((show BeforeTmp ⟨x,px⟩ ⟨x,px⟩ from _root_.trans (show BeforeTmp ⟨x,px⟩ ⟨y,py⟩ from u) (show BeforeTmp ⟨y,py⟩ ⟨x,px⟩ from t))),
      fun t => Classical.byContradiction fun u => l (congrArg Subtype.val (h.trichotomous ⟨x,px⟩ ⟨y,py⟩ t u))⟩
  constructor
  · apply (guard b f False).of_eq
    rintro ⟨x,y⟩
    by_cases k : x = y
    · subst y; simp only [a,ne_eq,not_true_eq_false,and_false,if_false,false_iff]
      exact fun u => h.wf.irrefl.irrefl ⟨x,u.1⟩ u.2.2
    simp [a,k,and_assoc]
  apply (guard b g True).of_eq
  rintro ⟨x,y⟩
  by_cases k : x = y
  · subst y; simp only [a,ne_eq,not_true_eq_false,and_false,if_false,true_iff]
    exact fun u => h.wf.irrefl.irrefl ⟨x,u.1⟩ u.2.2
  by_cases hx : p x <;> by_cases hy : p y <;> simp [a,k,hx,hy]
  exact e x y hx hy k

structure Link (P : ℕ → Prop) (Q : Declared.Order) : Prop where
  code : Q.rel = lex
  agree : ∀ i, inside Q i ↔ Live P i

theorem host_iff (h : Legit P) : (∃ Q, Link P Q) ↔ ComputablePred P := by
  constructor
  · rintro ⟨Q,s⟩
    have l : ComputablePred (fun a => inside Q (Nat.pair a 0)) := Computable.computablePred
      (Q.domain_dec.decide.comp (Primrec₂.natPair.comp Primrec.id (Primrec.const 0)).to_comp)
    exact l.of_eq fun a => (s.agree _).trans (by simp [Live,key])
  intro d
  have l : ComputablePred (Live P) := Computable.computablePred
    (d.decide.comp (Computable.fst.comp Computable.unpair))
  obtain ⟨b,f⟩ := standard_names (fun i _ => Live P i)
    (show ComputablePred (fun z : ℕ × ℕ => Live P z.1) from
      Computable.computablePred (l.decide.comp Computable.fst)).to_re
  have eq : Descent.inside standard (some b) = Live P := by
    funext x; simp [Descent.inside,f]
  have w : IsWellOrder {i // Descent.inside standard (some b) i}
      (fun x y => standard lex x.val y.val) := by rw [eq]; exact wellOrder h
  have k : ComputablePred (Descent.inside standard (some b)) := eq.symm ▸ l
  exact ⟨⟨some b,lex,k,edges k w,w⟩,rfl,fun i => iff_of_eq (congrFun eq i)⟩

abbrev size (h : Legit P) := @type _ (Before P) (wellOrder h)

def copy (T : Presentation) (t : ℕ) (a : P (tag t T.index)) : T.lt ↪r Before P := by
  let f : R5KSeedSource.Line T t → Line P := fun x => ⟨x.val,
    (show P x.val.unpair.1 from ((std_domain T t _).mp x.property).symm ▸ a)⟩
  let d : (fun x y : R5KSeedSource.Line T t => standard lex x.val y.val) ↪r Before P :=
    ⟨⟨f,fun _ _ e => Subtype.ext (congrArg (fun i : Line P => i.val) e)⟩,Iff.rfl⟩
  exact (sortedIso T t).symm.toRelEmbedding.trans d

theorem exact_size (h : Legit P) (d : Covers P) : size h = κ := by
  letI := wellOrder h
  refine le_antisymm (le_of_not_gt ?_) (Thin.Bare.pto_le ?_)
  · intro l
    obtain ⟨x,e⟩ := typein_surj (Before P) l
    obtain ⟨Q,s,_,v,_⟩ := prefixAt h x
    exact (lt_irrefl κ) (R5KFairOrdinary.source_iff.mp ⟨Q,s,v.trans e⟩)
  intro Q q
  obtain ⟨T,k,p,b⟩ := R5KClosure.witness Q q
  obtain ⟨B,t,e,a⟩ := d T k p
  letI := T.wo
  have z : T.lt ↪r Before P := e ▸ copy B t a
  exact ((epsilonAbove_lt _).trans b).le.trans z.ordinal_type_le

variable {Q : Declared.Order}

def Link.iso (u : Link P Q) : Prior Q ≃r Before P where
  toFun x := ⟨x.val,(u.agree _).mp x.property⟩
  invFun x := ⟨x.val,(u.agree _).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro x y
    change standard lex x.val y.val ↔ standard Q.rel x.val y.val
    rw [u.code]

theorem Link.row (u : Link P Q) (h : Legit P) (x : Row Q) :
    ∃ T, Slice Q T ∧ T.otp = @typein _ (Prior Q) Q.wo x ∧
      ∀ i, inside T i ↔ inside Q i ∧ standard Q.rel i x.val := by
  letI := Q.wo
  letI := wellOrder h
  obtain ⟨T,s,r,v,l⟩ := prefixAt h (u.iso x)
  have j (i) : inside T i ↔ inside Q i ∧ standard Q.rel i x.val := by rw [u.agree,u.code]; exact l i
  exact ⟨T,⟨r.trans u.code.symm,s,x,j⟩,v.trans (typein_apply u.iso.toInitialSeg x),j⟩

theorem Link.total (u : Link P Q) (h : Legit P) (d : Covers P) :
    Q.otp = κ ∧ ¬provable Q ∧ ∀ T, SourceTree T → ∃ Z, Slice Q Z ∧ Nonempty (Prior T ≃r Prior Z) := by
  letI := Q.wo
  letI := wellOrder h
  have g : Q.otp = κ := (type_eq.mpr ⟨u.iso⟩).trans (exact_size h d)
  refine ⟨g,fun p => g.not_lt (R5KFairOrdinary.source_iff.mp ⟨_,source p,rfl⟩),fun T s => ?_⟩
  obtain ⟨x,e⟩ := typein_surj (Prior Q) ((R5KFairOrdinary.source_iff.mp ⟨T,s,rfl⟩).trans_eq g.symm)
  obtain ⟨Z,v,t,_⟩ := u.row h x
  letI := T.wo
  letI := Z.wo
  exact ⟨Z,v,type_eq.mp (t.trans e).symm⟩
end R5KUniformSource
