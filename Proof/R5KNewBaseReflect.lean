import R5KNewBaseModel
set_option autoImplicit false
noncomputable section
namespace R5KNewBase.Mobile
open Function R5KFairCompile R5KLogic R5KLowerGap
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KFairMobile (U Node embed base extra value)

def R : Node → Node → Prop
  | .inl x,.inl y => Mem R5KNewBase.V x y
  | .inl _,.inr _ => True
  | .inr _,.inl _ => False
  | .inr x,.inr y => x < y

def V : Relation U := fun _ x y => R (embed x) (embed y)
abbrev Real (σ : ℕ → U) (p : Formula) := p.Real V (fun _ => True) σ (fun _ _ => False)
def lift : U → Big := Sum.map dec id

theorem lift_inj : Injective lift := by
  rintro (x|x) (y|y) <;> simp [lift,inj.eq_iff]

theorem bridge (x y : U) : Mem V x y ↔ largeMem (lift x) (lift y) := by
  rcases x with x|x <;> rcases y with y|y <;> try rfl
  exact R5KFairMobile.extra_lt x y

theorem put (c : Term) (i : ℕ) (x : U) : ∃ b, (eval b).2 = update (eval c).2 i (lift x) := by
  rcases x with x|x
  · obtain ⟨a,e⟩ := term x; refine ⟨.put i a c,?_⟩
    change _ = update (eval c).2 i (Sum.inl (dec x)); rw [← e]; rfl
  exact ⟨.point i x c,rfl⟩

theorem env (σ : ℕ → U) (n : ℕ) : ∃ c, ∀ i < n, (eval c).2 i = lift (σ i) := by
  induction n with
  | zero => exact ⟨.low,by simp⟩
  | succ n ih =>
    obtain ⟨c,t⟩ := ih; obtain ⟨z,e⟩ := put c n (σ n)
    refine ⟨z,fun i l => ?_⟩; rw [e]
    by_cases a : i = n
    · subst i; rw [update_self]
    rw [update_of_ne a]; exact t _ (by omega)

variable {p q : Formula}

def Pass (p : Formula) := ∀ (σ : ℕ → U) (c : Term),
  (∀ i, p.free false i → lift (σ i) = (eval c).2 i) → (Real σ p ↔ truth (eval c).2 p)

theorem pass_mem (i j : ℕ) : Pass (bel i j) := by
  intro σ c h
  rw [bel,truth,← h i ⟨rfl,.inl rfl⟩,← h j ⟨rfl,.inr rfl⟩]
  exact bridge _ _

theorem pass_and (a : Pass p) (b : Pass q) : Pass (.and p q) := by
  intro σ c h
  exact and_congr (a _ c (fun _ e => h _ (.inl e))) (b _ c (fun _ e => h _ (.inr e)))

theorem pass_ex (i : ℕ) (a : Pass p) : Pass (.ex i p) := by
  intro σ c h
  have r (x : U) : Real (update σ i x) p ↔ truth (update (eval c).2 i (lift x)) p := by
    obtain ⟨b,e⟩ := put c i x; rw [← e]
    apply a; intro j m; rw [e]
    by_cases u : j = i
    · subst j; simp
    rw [update_of_ne u,update_of_ne u]; exact h _ ⟨fun _ => u,m⟩
  rw [Real,Formula.Real,truth]
  constructor
  · rintro ⟨x,t⟩; exact ⟨_,(r x).mp t⟩
  rintro ⟨x|x,t⟩
  · refine ⟨base (code (.find p i c)),(r _).mpr ?_⟩
    change truth (update _ _ (.inl (dec _))) p; rw [dec_code]
    exact Classical.epsilon_spec (show ∃ z, truth (update (eval c).2 i (.inl z)) p from ⟨x,t⟩)
  exact ⟨extra x,(r _).mpr t⟩

theorem reflect {b : Bool} (m : Matrix b p) : Pass p := by
  induction m with
  | eq i j =>
    intro σ c h
    rw [Real,Formula.Real,truth,← h i ⟨rfl,.inl rfl⟩,← h j ⟨rfl,.inr rfl⟩,lift_inj.eq_iff]
  | mem => exact pass_mem _ _
  | neg _ ih => exact fun σ c h => not_congr (ih σ c h)
  | both _ _ j k => exact pass_and j k
  | exists' _ _ _ ih => exact pass_ex _ ih
  | bd _ _ _ _ ih => exact pass_ex _ (pass_and (pass_mem _ _) ih)

theorem filter {b : Bool} (m : Matrix b p) (σ : ℕ → U) (a : ℕ) :
    ∃ z, ∀ x, Mem V x (base z) ↔ Mem V x (base a) ∧ Real (update σ 0 x) p := by
  obtain ⟨c,e⟩ := env σ p.bound; obtain ⟨u,g⟩ := term a
  refine ⟨code (.filter p u c),?_⟩
  rintro (x|x)
  · change dec x ∈ dec (code _) ↔ dec x ∈ dec a ∧ _
    rw [dec_code,← g]; change dec x ∈ ZFSet.sep (fun z => truth (update (eval c).2 0 (.inl z)) p) (val u) ↔ _
    rw [ZFSet.mem_sep]
    obtain ⟨d,t⟩ := put c 0 (base x)
    refine and_congr Iff.rfl (Iff.symm ?_)
    change Real _ p ↔ truth (update (eval c).2 0 (lift (base x))) p
    rw [← t]; apply reflect m
    intro i h; rw [t]; by_cases r : i = 0
    · subst i; simp
    rw [update_of_ne r,update_of_ne r]; exact (e _ (Formula.free_lt h)).symm
  exact iff_of_false id (fun h => h.1)

theorem separate (m : Matrix true p) (fr : ¬p.free false 2) (σ : ℕ → U) (a : ℕ)
    (h : ∀ x, Mem V x (σ 1) → Real (update σ 0 x) p → Mem V x (base a)) :
    Real σ (.ex 2 (Source.sep p)) := by
  obtain ⟨z,v⟩ := filter (Matrix.both (.mem 0 1) m) σ a
  rw [Real,Source.sep_real fr,real_select fr]
  refine ⟨base z,fun x => ?_⟩
  rw [v]; simp (disch := decide) only [Real,Formula.Real,bel,update_self,update_of_ne]
  exact ⟨And.right,fun t => ⟨h x t.1 t.2,t⟩⟩

theorem absolute (m : Matrix true p) (σ : ℕ → ℕ) :
    Real (base ∘ σ) p ↔ R5KNewBase.Real σ p := by
  symm; apply Matrix.absolute m (⟨base,fun _ _ e => Sum.inl.inj e⟩ : ℕ ↪ U) (fun _ _ => Iff.rfl) _ (fun _ => rfl)
  rintro _ (i|i) e
  · exact ⟨i,rfl⟩
  exact e.elim

end R5KNewBase.Mobile
namespace R5KNewBase
open Function R5KFairCompile R5KLogic R5KLowerGap
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KFairMobile (base)
variable {p : Formula}

theorem separate (m : Matrix true p) (fr : ¬p.free false 2) (σ : ℕ → ℕ) :
    Real σ (.ex 2 (Source.sep p)) := by
  obtain ⟨z,v⟩ := Mobile.filter m (base ∘ σ) (σ 1)
  rw [Real,Source.sep_real fr,real_select fr]
  refine ⟨z,fun x => ?_⟩
  have t := v (base x); rw [← comp_update,Mobile.absolute m] at t; exact t

theorem collected (m : Matrix true p) (fr : ¬p.free false 3) (σ : ℕ → ℕ) :
    Real σ (Schema.collect p) := by
  rw [Real,Schema.collect_real m fr]
  intro h
  obtain ⟨c,e⟩ := Mobile.env (base ∘ σ) p.bound; obtain ⟨a,g⟩ := term (σ 2)
  refine ⟨code (.image p a c),fun x hx => ?_⟩
  have link (y : ℕ) : Real (update (update σ 0 x) 1 y) p ↔
      truth (update (update (eval c).2 0 (.inl (dec x))) 1 (.inl (dec y))) p := by
    obtain ⟨d,r⟩ := Mobile.put c 0 (base x)
    obtain ⟨u,t⟩ := Mobile.put d 1 (base y)
    rw [r] at t
    rw [← Mobile.absolute m,comp_update,comp_update]
    change _ ↔ truth (update (update (eval c).2 0 (Mobile.lift (base x))) 1 (Mobile.lift (base y))) p
    rw [← t]; apply Mobile.reflect m
    intro i k; rw [t]; by_cases j : i = 1
    · subst i; simp
    rw [update_of_ne j,update_of_ne j]; by_cases l : i = 0
    · subst i; simp
    rw [update_of_ne l,update_of_ne l]; exact (e _ (Formula.free_lt k)).symm
  obtain ⟨y,b⟩ := h x hx
  obtain ⟨u,r⟩ := term x
  let w := code (.find p 1 (.put 0 u c))
  have eq : dec w = branch p (eval c).2 (dec x) := by rw [← r]; exact dec_code _
  refine ⟨w,?_,(link _).mpr ?_⟩
  · rw [Mem,V,dec_code,eq]
    apply (R5KFairOrdinal.img_mem (branch p (eval c).2) (val a) _).mpr
    exact ⟨dec x,by rw [g]; exact hx,rfl⟩
  rw [eq]
  exact Classical.epsilon_spec (show ∃ z, truth (update (update (eval c).2 0 (.inl (dec x))) 1 (.inl z)) p
    from ⟨_,(link _).mp b⟩)
end R5KNewBase
