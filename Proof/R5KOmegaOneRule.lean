import R4LogicPure

/-! 只以内部第一不可数序数作收集的输入集。 -/
set_option autoImplicit false
noncomputable section
namespace R5KOmegaOneRule
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Formula Function BoundedDef
open R4Logic (NumberSet)
open HeadBackground (weaken)
open Val (imp_matrix all_matrix alt_matrix)
variable {U : Type} {V : Relation U} {A a w : U} {σ : ℕ → U} {ζ : ℕ → U → Prop}
  {p : Formula} {F : Set Formula}

abbrev Onto := Formula.ex 2 R4Logic.Small.surjection.form
def small := alt (R4Logic.Small.empty (i := 1) (n := 2) (by decide)).form Onto

def head := Formula.ex 0 (.and
  (.ex 1 (.and (.eq 1 2) (.and R4Logic.Small.good.form (.neg Onto))))
  (.all 1 (.imp (bel 1 2) small)))

def cover := Formula.ex 0 (.and (.eq 0 2) (.all 1 small))
def marker := Formula.ex 2 (.and head cover)
def gather (p : Formula) := head.imp (Schema.collect p)

def HeadAt (V : Relation U) (A : U) := ∃ w, NumberSet V w ∧ LeastUncountable V A w
def Covers (V : Relation U) (A : U) := ∀ a, Small V a A

theorem small_real : small.Real V (fun _ => True) σ ζ ↔ Small V (σ 1) (σ 0) := by
  rw [small,real_alt,R4Logic.Small.spec,R4Logic.Source.cover_real]; rfl

theorem head_real : head.Real V (fun _ => True) σ ζ ↔ HeadAt V (σ 2) := by
  simp (disch := decide) only [head,Real,real_all,real_imp,bel,R4Logic.Small.spec,
    small_real,update_self,update_of_ne,exists_eq_left,Onto]
  unfold HeadAt LeastUncountable GapStudy.Separation.Small GapStudy.Separation.Zero Index.Zero Mem
  apply exists_congr; intro w; tauto

theorem cover_real : cover.Real V (fun _ => True) σ ζ ↔ Covers V (σ 2) := by
  simp (disch := decide) only [cover,Real,real_all,small_real,update_self,update_of_ne,
    exists_eq_left,Covers]

theorem marker_real : marker.Real V (fun _ => True) σ ζ ↔ ∃ A, HeadAt V A ∧ Covers V A := by
  simp only [marker,Real,head_real,cover_real,update_self]

theorem small_pure : Matrix false small := alt_matrix
  (weaken (R4Logic.Small.empty (i := 1) (n := 2) (by decide)).mat)
  (.exists' _ rfl (weaken R4Logic.Small.surjection.mat))

theorem head_pure : Matrix false head := .exists' _ rfl (.both
  (.exists' _ rfl (.both (.eq _ _) (.both (weaken R4Logic.Small.good.mat)
    (.neg (.exists' _ rfl (weaken R4Logic.Small.surjection.mat))))))
  (all_matrix _ (imp_matrix (.mem _ _) small_pure)))

open R4Logic hiding Small
inductive Rule : Formula → Prop where
  | ext : Rule R4Logic.Small.extension.form
  | pair : Rule (.ex 2 R4Logic.Small.pairing.form)
  | union : Rule (.ex 1 R4Logic.Small.union.form)
  | sep {p : Formula} : Matrix true p → ¬p.free false 2 → Rule (.ex 2 (Source.sep p))
  | induct {p : Formula} : Matrix false p → ¬p.free false 1 → Rule (Schema.foundation p)
  | collect {p : Formula} : Matrix true p → ¬p.free false 3 → Rule (gather p)
  | top : Rule marker

abbrev theory : Set Formula := {q | Rule q}

theorem isPure (h : Rule p) : Matrix false p := by
  cases h with
  | ext => exact PureProof.base_pure .ext
  | pair => exact PureProof.base_pure .pair
  | union => exact PureProof.base_pure .union
  | sep m f => exact PureProof.base_pure (.separate m f)
  | induct m f => exact PureProof.base_pure (.induction m f)
  | collect m f => exact imp_matrix head_pure (PureProof.base_pure (.collect m f))
  | top => exact .exists' _ rfl (.both head_pure
      (.exists' _ rfl (.both (.eq _ _) (all_matrix _ small_pure))))

/-- 限域规则的语义量化全部有界矩阵，但不量化收集的输入集。 -/
def At (V : Relation U) (A : U) :=
  ∀ {P : U × U → Prop}, Def V (up {id} id) P → Collected V A P

theorem at_head (h : Schema.Models V theory) (l : HeadAt V A) : At V A := by
  intro P d
  obtain ⟨q,m,f,ρ,k,v⟩ := collection_slots d A
  have t := h _ (Rule.collect m f) ρ (fun _ _ => False) (fun _ => trivial)
  rw [gather,real_imp,head_real] at t
  specialize t (k.symm ▸ l)
  have c := (Schema.collect_real m f).mp t
  rw [k] at c
  have e : (fun z : U × U => EdgeCode.Sat V q (update (update ρ 0 z.1) 1 z.2)) = P :=
    funext fun _ => propext (v _ _)
  rwa [e] at c

theorem reindex [Nonempty U] (c : At V A) (s : Small V a A)
    {P : U × U → Prop} (d : Def V (up {id} id) P) : Collected V a P := by
  intro total
  rcases s with empty|⟨f,g⟩
  · exact ⟨a,fun x m => (empty x m).elim⟩
  let R := fun z : U × U => ∃ x, Mem V x a ∧ Graph.Entry V f z.1 x ∧ P (x,z.2)
  have e : Def V (up {id} id) R := dSome (.const _)
    ((Def.entry (.const _) ((ident.fst id).fst id) (.snd _ _)).and
      (Stages.reindex d (.snd _ _) ((Term.snd _ id).fst id)))
  have t : ∀ i, Mem V i A → ∃ y, R (i,y) := by
    intro i n
    obtain ⟨x,k,_⟩ := g.1.2 _ n
    have m := (g.2 _).mpr ⟨_,k⟩
    obtain ⟨y,j⟩ := total x m
    exact ⟨y,x,m,k,j⟩
  obtain ⟨b,k⟩ := c e t
  refine ⟨b,fun x m => ?_⟩
  obtain ⟨i,u⟩ := (g.2 x).mp m
  obtain ⟨y,v,x',_,u',p'⟩ := k i (g.1.domain u)
  obtain rfl := g.1.single u u'
  exact ⟨y,v,p'⟩

variable [Nonempty U]

theorem base (h : Schema.Models V theory) (l : HeadAt V A) (s : Covers V A) :
    Schema.Models V Source.theory := by
  intro q r
  cases r with
  | ext => exact h _ Rule.ext
  | pair => exact h _ Rule.pair
  | union => exact h _ Rule.union
  | separate m f => exact h _ (Rule.sep m f)
  | induction m f => exact h _ (Rule.induct m f)
  | @collect p m f =>
    intro ρ η _
    apply (Schema.collect_real m f).mpr
    apply reindex (at_head h l) (s _)
    apply Def.apply m (e := fun i (z : U × U) => update (update ρ 0 z.1) 1 z.2 i)
    intro i
    by_cases u : i = 1
    · subst i; simp only [update_self]; exact .snd _ _
    simp only [update_of_ne u]
    by_cases v : i = 0
    · subst i; simp only [update_self]; exact ident.fst _
    simp only [update_of_ne v]; exact .const _

theorem models (h : Schema.Models V theory) : Schema.Models V Schema.K := by
  obtain ⟨A,l,s⟩ := marker_real.mp (h _ Rule.top (fun _ => Classical.arbitrary U)
    (fun _ _ => False) (fun _ => trivial))
  have e := base h l s
  obtain ⟨w,n,u⟩ := l
  have M := Source.kp e n
  have o := Source.omega e n
  exact Schema.k_models.mpr ⟨M,w,A,o,(M.w1_iff o A).mp u⟩

def FiniteProof (p : Formula) := ∃ F : Set Formula, F.Finite ∧ F ⊆ theory ∧ PureProof.Proves F p

theorem compile (Q : Declared.Order) (d : Bare.proves Schema.KNamed Q) :
    FiniteProof (R4Logic.sentence Q) := by
  obtain ⟨F,f,s,_,t⟩ := PureProof.finite (Γ := theory) (fun _ r => isPure r)
    (.exists' _ rfl (weaken (R4Logic.bounded_matrix Q)))
    (R4Logic.derive Q (fun _ r => (isPure r).first) (fun h => models h) d)
  exact ⟨F,f,s,t⟩

omit [Nonempty U] in
theorem sound (h : Schema.Models V theory) (d : FiniteProof p) : Valid V (fun _ => True) p := by
  obtain ⟨F,_,s,t⟩ := d
  induction t with
  | base e => exact (Set.notMem_empty _ e).elim
  | hyp e => exact h _ (s e)
  | rule r _ ih => exact Second.Rule.valid r.1 ih
end R5KOmegaOneRule
