import R5KRootReviewTree
set_option autoImplicit false
noncomputable section
namespace R5KRootReview
open Function R5KFairCompile R5KLogic R5KLowerGap
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KFairOrdinal (Used)

variable {X : Type} {R : Relation X} {a b p : X}

def exceptions (R : Relation X) (a : X) := {x | Mem R x a ∧ ¬Head.Ord R x}

theorem many (wf : WellFounded (Mem R)) (n : NumberSet R a) :
    Set.Infinite {x | Mem R x a} := by
  letI : IsWellFounded X (Mem R) := ⟨wf⟩
  intro fin
  obtain ⟨z,m,_⟩ := n.1
  obtain ⟨x,h,k⟩ := fin.exists_maximalFor (IsWellFounded.rank (Mem R)) _ ⟨z,m⟩
  obtain ⟨y,e,t⟩ := n.2.1 x h
  have l := IsWellFounded.rank_lt_of_rel (show Mem R x y from (t x).mpr (.inr rfl))
  exact l.not_ge (k e l.le)

theorem pair_not_trans (wf : WellFounded (Mem R)) (e : Graph.Pair R p a b) : ¬Head.Trans R p := by
  obtain ⟨s,d,j,k,r⟩ := e
  intro t
  have m := (j a).mpr (.inl rfl)
  rcases (r a).mp (t s ((r s).mpr (.inl rfl)) a m) with h|h
  · exact wf.irrefl.irrefl a (h.symm ▸ m)
  have u := (k a).mpr (.inl rfl)
  exact wf.irrefl.irrefl a (h.symm ▸ u)

theorem many_pairs (wf : WellFounded (Mem R)) (n : NumberSet R a) (g : Graph.OnDomain R b a) :
    (exceptions R b).Infinite := by
  have pick (x : X) : ∃ p, Mem R x a → Mem R p b ∧ ∃ y, Graph.Pair R p x y := by
    by_cases m : Mem R x a
    · obtain ⟨y,⟨u,e,h⟩,_⟩ := g.2 x m
      exact ⟨u,fun _ => ⟨e,y,h⟩⟩
    exact ⟨b,fun t => (m t).elim⟩
  choose f k using pick
  intro fin
  apply many wf n
  apply Set.Finite.of_injOn (f := f) _ _ fin
  · intro x h; obtain ⟨e,_,r⟩ := k x h
    exact ⟨e,fun l => pair_not_trans wf r l.1⟩
  intro x m y t e
  obtain ⟨_,_,u⟩ := k x m
  obtain ⟨_,_,v⟩ := k y t
  rw [e] at u; exact (u.injective v).1

theorem root_requires (wf : WellFounded (Mem R)) {Q : Declared.Order} (h : R4Logic.root R Q a) :
    ∃ f, Mem R f a ∧ (exceptions R f).Infinite := by
  obtain ⟨_,_,_,_,_,_,f,m,n,_,_,g,_⟩ := h
  exact ⟨f,m,many_pairs wf n g⟩

namespace Cut
open R5KNewBase (V)

inductive Safe : ℕ → Prop where
  | mk {x} : (exceptions V x).Finite → (∀ y, Mem V y x → Safe y) → Safe x

variable {x y : ℕ}

theorem Safe.few (h : Safe x) : (exceptions V x).Finite := by cases h; assumption

theorem Safe.down (h : Safe x) (m : Mem V y x) : Safe y := by cases h with | mk _ k => exact k y m

theorem ord_down (h : Head.Ord V x) (m : Mem V y x) : Head.Ord V y :=
  ⟨h.2 y m,fun z k => h.2 z (h.1 y m z k)⟩

theorem ord_safe (h : Head.Ord V x) : Safe x := by
  induction x using R5KNewBase.wf.induction with
  | h x ih =>
    refine .mk (Set.finite_empty.subset ?_) fun y m => ih y m (ord_down h m)
    exact fun _ e => (e.2 (ord_down h e.1)).elim

theorem Safe.sub (h : Safe x) (e : ∀ a, Mem V a y → Mem V a x) : Safe y :=
  .mk (h.few.subset fun a m => ⟨e a m.1,m.2⟩) fun a m => h.down (e a m)

theorem Safe.join (h : Safe x) (e : ∀ a, Mem V a y ↔ ∃ t, Mem V t x ∧ Mem V a t) : Safe y := by
  constructor
  · have f := h.few.biUnion (t := exceptions V) (fun _ m => (h.down m.1).few)
    apply f.subset
    intro a m
    obtain ⟨b,j,k⟩ := (e a).mp m.1
    exact Set.mem_biUnion ⟨j,fun o => m.2 (ord_down o k)⟩ ⟨k,m.2⟩
  intro a m; obtain ⟨b,j,k⟩ := (e a).mp m
  exact (h.down j).down k

abbrev U := {x // Safe x}
def W : Relation U := fun _ a b => Mem V a.1 b.1

def large : U := ⟨1,ord_safe R5KNewBase.good.2.1⟩
def small : U := ⟨0,large.property.down (by
  change Mem V 0 1; rw [Mem,V,R5KNewBase.dec_zero,R5KNewBase.dec_one]; exact R5KNewBase.small_lt)⟩

theorem abs {q : Formula} (m : Matrix true q) (σ : ℕ → U) :
    Real W σ q ↔ Real V (Subtype.val ∘ σ) q := by
  apply Matrix.absolute m (⟨Subtype.val,Subtype.val_injective⟩ : U ↪ ℕ) (fun _ _ => Iff.rfl) _
    (fun _ => rfl)
  exact fun a b h => ⟨⟨b,a.property.down h⟩,rfl⟩

theorem guards : Guards W small large := by
  constructor
  · have t := abs Small.good.mat (seed small large)
    simp (disch := decide) only [Real,Small.spec,seed,update_self,update_of_ne,comp_apply] at t
    exact t.mpr R5KNewBase.good
  intro f r
  have t := abs Small.surjection.mat (update (seed small large) 2 f)
  simp (disch := decide) only [Real,Small.spec,seed,update_self,update_of_ne,comp_apply] at t
  exact R5KNewBase.no_test f.1 (t.mp r)

theorem formed : Formed W := by
  refine ⟨R5KNewBase.wf.onFun (f := fun x : U => x.1),?_,?_,?_,?_⟩
  · intro a b h
    apply Subtype.ext; apply R5KNewBase.ext
    exact fun x => ⟨fun m => (h ⟨x,a.property.down m⟩).mp m,
      fun m => (h ⟨x,b.property.down m⟩).mpr m⟩
  · intro a b
    obtain ⟨z,h⟩ := R5KNewBase.pair a.1 b.1
    have s : Safe z := by
      constructor
      · apply ((Set.finite_singleton b.1).insert a.1).subset
        exact fun x m => (h x).mp m.1
      intro x m
      rcases (h x).mp m with rfl|rfl
      · exact a.property
      exact b.property
    refine ⟨⟨z,s⟩,fun x => ?_⟩
    exact (h x.1).trans (or_congr Subtype.val_inj Subtype.val_inj)
  · intro a; obtain ⟨z,h⟩ := R5KNewBase.union_set a.1
    refine ⟨⟨z,a.property.join h⟩,fun x => (h x.1).trans ?_⟩
    exact ⟨fun ⟨y,m,k⟩ => ⟨⟨y,a.property.down m⟩,m,k⟩,fun ⟨y,m,k⟩ => ⟨y.1,m,k⟩⟩
  intro q m f τ
  have t := R5KNewBase.separate m f (Subtype.val ∘ τ)
  rw [R5KNewBase.Real,Source.sep_real f,real_select f] at t
  rw [Real,Source.sep_real f,real_select f]
  obtain ⟨z,h⟩ := t
  refine ⟨⟨z,(τ 1).property.sub fun x j => ((h x).mp j).1⟩,fun x => (h x.1).trans ?_⟩
  exact and_congr Iff.rfl (by simpa only [comp_update] using (abs m (update τ 0 x)).symm)

theorem no_root (Q : Declared.Order) : ¬∃ x, R4Logic.root W Q x := by
  rintro ⟨x,h⟩
  have t := abs (bounded_matrix Q) (fun _ => x)
  simp only [Real,matrix_real,comp_apply] at t
  obtain ⟨f,m,j⟩ := root_requires R5KNewBase.wf (t.mp h)
  exact j (x.property.down m).few

theorem no_goal (Q : Declared.Order) (v : Bool → U) : ¬N.Holds W v (goal Q) :=
  fun h => no_root Q ((goal_iff ..).mp h)

theorem ord_filter (z : ℕ) : ∃ u : U, ∀ x, Mem V x u.val ↔ Mem V x z ∧ Head.Ord V x := by
  let test := Small.ordinal (by decide : 0 < 1)
  have f : ¬test.form.free false 2 := fun m => (by decide : ¬2 < 1) (test.choose_spec.2.1 _ m)
  have t := R5KNewBase.separate test.mat f (fun _ => z)
  rw [R5KNewBase.Real,Source.sep_real f,real_select f] at t
  obtain ⟨b,h⟩ := t
  simp only [Small.spec,update_self] at h
  have s : Safe b := by
    refine .mk (Set.finite_empty.subset ?_) fun x m => ord_safe ((h x).mp m).2
    exact fun _ e => (e.2 ((h _).mp e.1).2).elim
  exact ⟨⟨b,s⟩,h⟩

variable {q : Formula} {τ : ℕ → U}

theorem abs_hit (m : Matrix true q) (x y : U) :
    hit W τ q x y ↔ hit V (Subtype.val ∘ τ) q x.1 y.1 := by
  simpa only [hit,comp_update] using abs m (update (update τ 0 x) 1 y)

/- 利用新域的 image 项统一界定有解的行，容许其余行无解。 -/
open R5KFairMobile (base)
open R5KNewBase in
theorem partial_bound {p : Formula} (m : Matrix true p) (σ : ℕ → ℕ) :
    ∃ z, ∀ x, Mem V x (σ 2) → (∃ y, hit V σ p x y) → ∃ y, Mem V y z ∧ hit V σ p x y := by
  obtain ⟨c,e⟩ := Mobile.env (base ∘ σ) p.bound; obtain ⟨a,g⟩ := term (σ 2)
  refine ⟨code (.image p a c),fun x hx h => ?_⟩
  have link (y : ℕ) : R5KNewBase.Real (update (update σ 0 x) 1 y) p ↔
      truth (update (update (R5KNewBase.eval c).2 0 (.inl (dec x))) 1 (.inl (dec y))) p := by
    obtain ⟨d,r⟩ := Mobile.put c 0 (base x)
    obtain ⟨u,t⟩ := Mobile.put d 1 (base y)
    rw [r] at t
    rw [← Mobile.absolute m,comp_update,comp_update]
    change _ ↔ truth (update (update (R5KNewBase.eval c).2 0 (Mobile.lift (base x))) 1 (Mobile.lift (base y))) p
    rw [← t]; apply Mobile.reflect m
    intro i k; rw [t]; by_cases j : i = 1
    · subst i; simp
    rw [update_of_ne j,update_of_ne j]; by_cases l : i = 0
    · subst i; simp
    rw [update_of_ne l,update_of_ne l]; exact (e _ (Formula.free_lt k)).symm
  obtain ⟨y,b⟩ := h
  obtain ⟨u,r⟩ := term x
  let w := code (.find p 1 (.put 0 u c))
  have eq : dec w = branch p (R5KNewBase.eval c).2 (dec x) := by rw [← r]; exact dec_code _
  refine ⟨w,?_,(link _).mpr ?_⟩
  · rw [Mem,V,dec_code,eq]
    apply (R5KFairOrdinal.img_mem (branch p (R5KNewBase.eval c).2) (val a) _).mpr
    exact ⟨dec x,by rw [g]; exact hx,rfl⟩
  rw [eq]
  exact Classical.epsilon_spec (show ∃ z, truth (update (update (R5KNewBase.eval c).2 0 (.inl (dec x))) 1 (.inl z)) p
    from ⟨_,(link _).mp b⟩)

theorem ord_bound (m : Matrix true q) (σ : ℕ → U) :
    ∃ z, ∀ x, Mem W x (σ 2) → (∃ y : U, Head.Ord V y.val ∧ hit W σ q x y) →
      ∃ y, Mem W y z ∧ hit W σ q x y := by
  let test := Small.ordinal (by decide : 1 < 2)
  obtain ⟨z,h⟩ := partial_bound (.both test.mat m) (Subtype.val ∘ σ)
  obtain ⟨a,k⟩ := ord_filter z
  refine ⟨a,?_⟩
  rintro x e ⟨y,j,r⟩
  obtain ⟨b,l,t,u⟩ := h x.1 e ⟨y.1,(Small.spec _).mpr (by rw [update_self]; exact j),
    (abs_hit m x y).mp r⟩
  have o : Head.Ord V b := by simpa only [Small.spec,update_self] using t
  exact ⟨⟨b,ord_safe o⟩,(k b).mpr ⟨l,o⟩,(abs_hit m x _).mpr u⟩

def Hard (τ : ℕ → U) (q : Formula) (z : U) := {x : U | Mem W x (τ 2) ∧ Head.Ord V x.1 ∧
  ∀ y, hit W τ q x y → ¬Head.Ord V y.1 ∧ ¬Mem W y z}

theorem hard (m : Matrix true q) (g : Gap W τ q) (z : U) : (Hard τ q z).Infinite := by
  obtain ⟨a,r⟩ := ord_bound m τ
  obtain ⟨b,e⟩ := formed.pair a z
  obtain ⟨t,h⟩ := formed.union_set b
  have few : {x : U | Mem W x (τ 2) ∧ ¬Head.Ord V x.1}.Finite :=
    (τ 2).property.few.preimage (f := Subtype.val) Subtype.val_injective.injOn
  apply ((g.2 t).sdiff few).mono
  rintro x ⟨⟨u,k⟩,n⟩
  refine ⟨u,not_not.mp fun o => n ⟨u,o⟩,fun y j => ⟨fun o => ?_,fun l => ?_⟩⟩
  · obtain ⟨w,f,s⟩ := r x u ⟨y,o,j⟩
    exact k ⟨w,(h w).mpr ⟨a,(e a).mpr (.inl rfl),f⟩,s⟩
  exact k ⟨y,(h y).mpr ⟨z,(e z).mpr (.inr rfl),l⟩,j⟩

variable {Q : Declared.Order} {F : Set Formula}

theorem actual (d : Tree F false true [goal Q]) :
    ∃ q, Schema.collect q ∈ F ∧ Used (Schema.collect q) d ∧ Matrix true q ∧ ¬q.free false 3 ∧
      ∃ τ, Route W (Schema.collect q) τ d (start small large) ∧ Gap W τ q ∧
        ∀ z, (Hard τ q z).Infinite := by
  obtain ⟨p,j,u,m,f,σ,k,g⟩ := obstruction guards formed d (no_root Q)
  exact ⟨p,j,u,m,f,σ,k,g,hard m g⟩

/-- 同一程序、同一原树。见证从全域删去，不能把子域嵌入方向反用。 -/
theorem contrast (d : Tree F false true [goal Q]) :
    (∃ x, R4Logic.root V Q x) ∧ (∀ x, R4Logic.root V Q x → ¬Safe x) ∧
      ¬∃ x, R4Logic.root W Q x := by
  refine ⟨local_root (V := V) (s := 0) (l := 1) ⟨R5KNewBase.good,R5KNewBase.no_test⟩ d
    (fun _ _ b _ _ _ => R5KNewBase.source b _),fun x r s => ?_,no_root Q⟩
  obtain ⟨_,j,k⟩ := root_requires R5KNewBase.wf r
  exact k (s.down j).few

theorem named (pr : Bare.proves Schema.KNamed Q) :
    ∃ (F : Set Formula) (d : Tree F false true [goal Q]), F.Finite ∧ F ⊆ Source.theory ∧
      ∃ q, Schema.collect q ∈ F ∧ Used (Schema.collect q) d ∧ Matrix true q ∧ ¬q.free false 3 ∧
        ∃ τ, Route W (Schema.collect q) τ d (start small large) ∧ Gap W τ q ∧
          ∀ z, (Hard τ q z).Infinite := by
  obtain ⟨F,f,j,⟨d⟩⟩ := root_of_proof Q pr
  exact ⟨F,d,f,j,actual d⟩

end Cut
end R5KRootReview
