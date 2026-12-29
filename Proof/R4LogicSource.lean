import R4LogicProof

/-! A source presentation with bounded witnesses for basic set formation.
The two distinguished objects are free parameters in `guarded`, so a
putative surjection is tested by a bounded formula after instantiation. -/
namespace R4Logic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Reduct Formula Function
open Val.Bounded

namespace Small
variable {n i j k : ℕ} {P : Predicate} {U : Type} {V : Relation U}

noncomputable def form (h : Small n P) := h.choose

theorem mat (h : Small n P) : Matrix true h.form := h.choose_spec.1

theorem spec (h : Small n P) {σ : ℕ → U} {ζ : ℕ → U → Prop} :
    h.form.Real V (fun _ => True) σ ζ ↔ P U V σ := h.choose_spec.2.2 U V σ ζ

theorem entry (a : i < n) (b : j < n) (c : k < n) :
    Small n (fun _ V σ => Graph.Entry V (σ i) (σ j) (σ k)) := by
  change Small n (fun _ V σ => someIn V (σ i) fun p => Graph.Pair V p (σ j) (σ k))
  repeat' first | apply pair <;> omega | bound_step

theorem surjection : Small 3 (fun _ V σ => Graph.Surj V (σ 2) (σ 0) (σ 1)) := by
  apply equiv (P := fun _ V σ => Graph.OnDomain V (σ 2) (σ 0) ∧
    (allIn V (σ 2) fun p => someIn V (σ 0) fun x => someIn V (σ 1) fun y => Graph.Pair V p x y) ∧
    (allIn V (σ 1) fun y => someIn V (σ 0) fun x => Graph.Entry V (σ 2) x y))
  · repeat' first
      | apply onDomain <;> omega | apply pair <;> omega | apply entry <;> omega | bound_step
  intro U V σ
  constructor
  · rintro ⟨g,e,r⟩
    refine ⟨g,fun y => ⟨fun h => ?_,?_⟩⟩
    · obtain ⟨x,_,t⟩ := r y h
      exact ⟨x,t⟩
    rintro ⟨x,p,m,l⟩
    obtain ⟨_,_,_,t,q⟩ := e p m
    exact (q.injective l).2 ▸ t
  rintro ⟨g,h⟩
  refine ⟨g,?_,?_⟩
  · intro p m
    obtain ⟨x,y,t,q⟩ := g.1 _ m
    exact ⟨x,t,y,(h y).mpr ⟨x,p,m,q⟩,q⟩
  intro y t
  obtain ⟨x,e⟩ := (h _).mp t
  exact ⟨x,g.domain e,e⟩

theorem ordinal (a : i < n) : Small n (fun _ V σ => Head.Ord V (σ i)) := by
  change Small n (fun _ V σ => (allIn V (σ i) fun x => allIn V x fun y => Mem V y (σ i)) ∧
    (allIn V (σ i) fun x => allIn V x fun y => allIn V y fun z => Mem V z x))
  repeat' bound_step

theorem good : Small 2 (fun _ V σ => NumberSet V (σ 0) ∧ Head.Ord V (σ 1) ∧ ¬Index.Zero V (σ 1)) :=
  (numberSet (by decide)).both ((ordinal (by decide)).both (empty (by decide)).neg)

theorem extension : Small 2 (fun _ V σ => (∀ t, Mem V t (σ 0) ↔ Mem V t (σ 1)) → σ 0 = σ 1) := by
  apply equiv (P := fun _ V σ => (allIn V (σ 0) fun t => Mem V t (σ 1)) →
    (allIn V (σ 1) fun t => Mem V t (σ 0)) → σ 0 = σ 1)
  · repeat' bound_step
  intro U V σ
  exact ⟨fun h l => h (fun t => (l t).mp) (fun t => (l t).mpr),
    fun h f g => h fun t => ⟨f t,g t⟩⟩

theorem pairing : Small 3 (fun _ V σ => Graph.Double V (σ 2) (σ 0) (σ 1)) :=
  double (by decide) (by decide) (by decide)

theorem union : Small 2 (fun _ V σ =>
    ∀ t, Mem V t (σ 1) ↔ ∃ x, Mem V x (σ 0) ∧ Mem V t x) := by
  apply equiv (P := fun _ V σ =>
    (allIn V (σ 1) fun t => someIn V (σ 0) fun x => Mem V t x) ∧
    (allIn V (σ 0) fun x => allIn V x fun t => Mem V t (σ 1)))
  · repeat' bound_step
  intro U V σ
  exact ⟨fun ⟨f,g⟩ t => ⟨f t,fun ⟨x,m,k⟩ => g x m t k⟩,
    fun h => ⟨fun t => (h t).mp,fun x m t k => (h t).mpr ⟨x,m,k⟩⟩⟩
end Small

namespace Source
variable {U : Type} {V : Relation U} {p : Formula} {σ : ℕ → U} {ζ : ℕ → U → Prop}

def sep (q : Formula) :=
  (every 0 2 ((bel 0 1).and q)).and (every 0 1 (q.imp (bel 0 2)))

theorem sep_small (m : Matrix true p) : Matrix true (sep p) :=
  .both (every_small (by decide) (.both (.mem _ _) m))
    (every_small (by decide) (imp_small m (.mem _ _)))

theorem sep_real (f : ¬p.free false 2) :
    (Formula.ex 2 (sep p)).Real V (fun _ => True) σ ζ ↔ (select p).Real V (fun _ => True) σ ζ := by
  rw [real_select f]
  simp (disch := decide) only [sep,Real,every_real,real_imp,bel,Mem,update_self,update_of_ne,
    update_comm (show (2 : ℕ) ≠ 0 by decide),real_update f]
  apply exists_congr
  intro y
  exact ⟨fun ⟨l,r⟩ x => ⟨l x,fun ⟨a,b⟩ => r x a b⟩,
    fun h => ⟨fun x => (h x).mp,fun x a b => (h x).mpr ⟨a,b⟩⟩⟩

inductive Base : Formula → Prop where
  | ext : Base Small.extension.form
  | pair : Base (.ex 2 Small.pairing.form)
  | union : Base (.ex 1 Small.union.form)
  | separate {q : Formula} : Matrix true q → ¬q.free false 2 → Base (.ex 2 (sep q))
  | collect {q : Formula} : Matrix true q → ¬q.free false 3 → Base (Schema.collect q)
  | induction {q : Formula} : Matrix false q → ¬q.free false 1 → Base (Schema.foundation q)

theorem first (h : Base p) : p.firstOrder := by
  cases h with
  | ext => exact Small.extension.mat.first
  | pair => exact Small.pairing.mat.first
  | union => exact Small.union.mat.first
  | separate m _ => exact (sep_small m).first
  | collect m f => exact Schema.Base.pure (.collect m f)
  | induction m f => exact Schema.Base.pure (.induction m f)

abbrev theory : Set Formula := {q | Base q}

theorem ext_real : Small.extension.form.Real V (fun _ => True) σ ζ ↔
    extensional.Real V (fun _ => True) σ ζ := by
  simp (disch := decide) only [Small.spec,extensional,real_imp,real_all,real_iffF,
    Real,bel,Mem,update_self,update_of_ne]

theorem pair_real : (Formula.ex 2 Small.pairing.form).Real V (fun _ => True) σ ζ ↔
    pairAx.Real V (fun _ => True) σ ζ := by
  simp (disch := decide) only [Small.spec,pairAx,real_all,real_iffF,real_alt,
    Real,bel,Mem,Graph.Double,update_self,update_of_ne]

theorem union_real : (Formula.ex 1 Small.union.form).Real V (fun _ => True) σ ζ ↔
    unionAx.Real V (fun _ => True) σ ζ := by
  simp (disch := decide) only [Small.spec,unionAx,real_all,real_iffF,
    Real,bounded,bel,Mem,update_self,update_of_ne]

theorem of_kp (M : KP V) [Nonempty U] : Schema.Models V theory := by
  intro q h σ ζ t
  change Base q at h
  cases h with
  | ext => exact ext_real.mpr (M.basic _ .ext σ ζ t)
  | pair => exact pair_real.mpr (M.basic _ .pair σ ζ t)
  | union => exact union_real.mpr (M.basic _ .union σ ζ t)
  | separate m f => exact (sep_real f).mpr (M.basic _ (.sep m f) σ ζ t)
  | collect m f => exact Schema.base_iff.mpr M _ (.collect m f) σ ζ t
  | induction m f => exact Schema.base_iff.mpr M _ (.induction m f) σ ζ t

variable (H : Schema.Models V theory)
include H

theorem regular : Valid V (fun _ => True) regAx := by
  intro σ ζ t
  simp (disch := decide) only [regAx,real_imp,Real,real_all,update_self,update_of_ne]
  rintro ⟨x,m⟩
  by_contra none
  let p := (bel 0 2).neg
  have sm : Matrix false p := .neg (.mem _ _)
  have fr : ¬p.free false 1 := by simp [p,free,bel]
  have ind := (Schema.foundation_real sm fr).mp
    (H _ (Base.induction sm fr) (fun _ => σ 0) ζ t)
  simp (disch := decide) only [Schema.Inducts,EdgeCode.Sat,p,Real,bel,Mem,update_self,update_of_ne] at ind
  exact ind (fun i ih a => none ⟨i,a,ih⟩) x m

variable {w a : U} [Nonempty U]

theorem kp (n : NumberSet V w) : KP V := by
  apply Schema.base_iff.mp
  intro q h σ ζ t
  cases h with
  | collect m f => exact H _ (Base.collect m f) σ ζ t
  | induction m f => exact H _ (Base.induction m f) σ ζ t
  | basic b =>
    cases b with
    | ext => exact ext_real.mp (H _ Base.ext σ ζ t)
    | pair => exact pair_real.mp (H _ Base.pair σ ζ t)
    | union => exact union_real.mp (H _ Base.union σ ζ t)
    | sep m f => exact (sep_real f).mp (H _ (Base.separate m f) σ ζ t)
    | empty =>
      obtain ⟨o,_,e⟩ := n.1
      simp (disch := decide) only [emptyAx,Real,real_all,update_self,update_of_ne]
      exact ⟨o,e⟩
    | infinity =>
      rw [infinityAx,Real]
      exact ⟨w,(Head.inductive_real 0 (by decide) (by decide)).mpr
        (by rw [update_self]; exact ⟨n.1,n.2.1⟩)⟩
    | reg => exact regular H σ ζ t

/-- For each given inductive a use induction on x ∈ w → x ∈ a.
No intersection of a class of inductive sets is formed. -/
theorem omega (n : NumberSet V w) : Head.Omega V w := by
  have M := kp H n
  refine ⟨⟨n.1,n.2.1⟩,fun t h => ?_⟩
  have d : FO V {id} (fun x => Mem V x w → Mem V x t) :=
    (FO.small (BoundedDef.Def.mem ident (.const w))).imp
      (.small (BoundedDef.Def.mem ident (.const t)))
  apply M.induction d
  intro x ih m
  rcases n.2.2 x m with e|⟨j,r,s⟩
  · obtain ⟨o,l,y⟩ := h.1
    exact M.facts.ext o x (fun u => iff_of_false (y u) (e u)) ▸ l
  obtain ⟨y,l,p⟩ := h.2 j (ih j ((s _).mpr (.inr rfl)) r)
  exact M.facts.ext y x (fun u => (p u).trans (s u).symm) ▸ l

theorem models (n : NumberSet V w) (o : Head.Ord V a) (ne : ¬Index.Zero V a)
    (no : ¬∃ f, Graph.Surj V f w a) : Schema.Models V Schema.K := by
  have M := kp H n
  have l := omega H n
  have large : Larger V a w := fun e => ((M.small_iff (M.omega_ord l) a).mpr e).elim ne no
  obtain ⟨i,k,_⟩ := M.first_uncountable o large
  exact Schema.k_models.mpr ⟨M,w,i,l,k⟩

omit H in
theorem equivalent : Schema.Models V Schema.K ↔ Schema.Models V theory ∧
    ∃ w a, NumberSet V w ∧ Head.Ord V a ∧ ¬Index.Zero V a ∧ ¬∃ f, Graph.Surj V f w a := by
  constructor
  · intro m
    obtain ⟨M,w,a,n,k⟩ := Schema.k_models.mp m
    have l := (M.w1_iff n a).mpr k
    have r : NumberSet V w := by
      refine ⟨n.1.1,n.1.2,?_⟩
      intro x h
      rcases ((M.omega_iff n x).mp h).2.1 with e|⟨i,t,s⟩
      · exact .inl e
      exact .inr ⟨i,(M.omega_ord n).1 x h i t,s⟩
    exact ⟨of_kp M,w,a,r,l.1,fun e => l.2.1 (.inl e),fun t => l.2.1 (.inr t)⟩
  rintro ⟨m,w,a,n,o,ne,no⟩
  exact models m n o ne no

omit H [Nonempty U] in
theorem cover_real : (Formula.ex 2 Small.surjection.form).Real V (fun _ => True) σ ζ ↔
    ∃ f, Graph.Surj V f (σ 0) (σ 1) := by
  simp (disch := decide) only [Real,Small.spec,update_self,update_of_ne]

variable (Q : Declared.Order)

noncomputable def guarded : Formula :=
  Small.good.form.imp (alt (.ex 2 Small.surjection.form) (sentence Q))

omit H [Nonempty U] in
theorem guarded_first : (guarded Q).firstOrder := by
  exact ⟨Small.good.mat.first,Small.surjection.mat.first,(bounded_matrix Q).first⟩

theorem guarded_valid (pr : Bare.proves Schema.KNamed Q) :
    Valid V (fun _ => True) (guarded Q) := by
  intro ρ η _
  rw [guarded,real_imp,Small.spec,real_alt,cover_real,sentence_real]
  rintro ⟨n,o,ne⟩
  exact or_iff_not_imp_left.mpr fun no => root_model Q (models H n o ne no) pr

omit H [Nonempty U] in
theorem guarded_proof (pr : Bare.proves Schema.KNamed Q) :
    Calibration.Derives (Readback.thin ∅) theory (guarded Q) := by
  apply complete
  intro Y _ W D non _ hyp
  have m : Schema.Models W theory := fun p h =>
    (Defined.pure_valid non (first h)).mp (hyp _ h)
  exact (Defined.pure_valid non (guarded_first Q)).mpr (guarded_valid m Q pr)

/-- The formulation with the existence of the two distinguished objects
as a single additional assumption has exactly the original K models. -/
noncomputable def distinguished : Formula :=
  .ex 0 (.ex 1 (.and Small.good.form (.neg (.ex 2 Small.surjection.form))))

omit H [Nonempty U] in
theorem distinguished_real : distinguished.Real V (fun _ => True) σ ζ ↔
    ∃ w a, NumberSet V w ∧ Head.Ord V a ∧ ¬Index.Zero V a ∧ ¬∃ f, Graph.Surj V f w a := by
  simp (disch := decide) only [distinguished,Real,Small.spec,update_self,update_of_ne,and_assoc]

omit H in
theorem exact_models : Schema.Models V (insert distinguished theory) ↔ Schema.Models V Schema.K := by
  rw [equivalent]
  constructor
  · intro h
    exact ⟨fun _ m => h _ (.inr m),distinguished_real.mp (h _ (.inl rfl)
      (fun _ => Classical.arbitrary U) (fun _ _ => False) (fun _ => trivial))⟩
  rintro ⟨h,t⟩ p (rfl|q)
  · exact fun _ _ _ => distinguished_real.mpr t
  exact h p q

omit H [Nonempty U] in
theorem source_proof (pr : Bare.proves Schema.KNamed Q) :
    Calibration.Derives (Readback.thin ∅) (insert distinguished theory) (sentence Q) := by
  refine derive Q ?_ (fun h => exact_models.mp h) pr
  rintro p (rfl|m)
  · exact ⟨Small.good.mat.first,Small.surjection.mat.first⟩
  exact first m

#print axioms exact_models
#print axioms guarded_proof
#print axioms source_proof
end Source
end R4Logic
