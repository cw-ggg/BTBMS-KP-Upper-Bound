import R5KNewBase
import R5KFairAudit
set_option autoImplicit false
noncomputable section
namespace R5KRootReview
open Function R5KFairCompile R5KLogic R5KLowerGap
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KFairOrdinal (Used)

variable {U α : Type} {V : Relation U} {a c : α} {F : Set Formula} {Γ : List (N α)}
  {v : α → U} {s l : U} {Q : Declared.Order} {p : Formula}

abbrev Real (V : Relation U) (τ : ℕ → U) (p : Formula) :=
  p.Real V (fun _ => True) τ (fun _ _ => False)

structure Guards (V : Relation U) (s l : U) : Prop where
  good : NumberSet V s ∧ Head.Ord V l ∧ ¬Index.Zero V l
  tests : ∀ f, ¬Graph.Surj V f s l

/-- 只记录实际子树。全称只准取反例，切和合取只准进入主式为假的一侧。 -/
noncomputable def Route (V : Relation U) (p : Formula) (τ : ℕ → U) :
    {α : Type} → {a c : α} → {Γ : List (N α)} → Tree F a c Γ → (α → U) → Prop
  | _,_,_,_, @Tree.source _ _ _ _ A q _ _ _, σ => p = q ∧ ∃ r, A = tr r true q ∧ τ = σ ∘ r
  | _,_,_,_, .weak _ d, σ | _,_,_,_, .left d, σ | _,_,_,_, .right d, σ
  | _,_,_,_, .ex _ d, σ => Route V p τ d σ
  | _,_,_,_, @Tree.both _ _ _ _ _ A B d e, σ =>
      (¬N.Holds V σ A ∧ Route V p τ d σ) ∨ (¬N.Holds V σ B ∧ Route V p τ e σ)
  | _,_,_,_, .cut A d e, σ =>
      (¬N.Holds V σ A ∧ Route V p τ d σ) ∨ (N.Holds V σ A ∧ Route V p τ e σ)
  | _,_,_,_, @Tree.all _ _ _ _ _ P d, σ =>
      ∃ x, ¬N.Holds V (extend σ x) P ∧ Route V p τ d (extend σ x)
  | _,_,_,_, _,_ => False

def Miss (V : Relation U) (v : α → U) (Γ : List (N α)) := ∀ A ∈ Γ, ¬N.Holds V v A

theorem Miss.cons {A : N α} (h : Miss V v Γ) (n : ¬N.Holds V v A) : Miss V v (A :: Γ) := by
  intro D m; rcases List.mem_cons.mp m with rfl|m; exact n; exact h D m

theorem Miss.tail {A : N α} (h : Miss V v (A :: Γ)) : Miss V v Γ :=
  fun _ m => h _ (List.mem_cons_of_mem _ m)

def Failure (V : Relation U) (d : Tree F a c Γ) (v : α → U) :=
  ∃ p ∈ F, Source.Base p ∧ Used p d ∧ ∃ τ, Route V p τ d v ∧ ¬Real V τ p

theorem walk (g : Guards V s l) (d : Tree F a c Γ) (sm : v a = s) (lg : v c = l)
    (h : Miss V v Γ) : Failure V d v := by
  induction d with
  | ident A =>
    exact (h _ (List.mem_cons_of_mem _ List.mem_cons_self) ((N.holds_dual ..).mpr
      (h A List.mem_cons_self))).elim
  | refl => exact (h _ List.mem_cons_self rfl).elim
  | @subst α _ _ x y a b d e s r left right =>
    have eq := not_not.mp (show ¬ v x ≠ v y from h _ List.mem_cons_self)
    have same {i j : α} (u : Change x y i j) : v i = v j := by
      rcases u with rfl|⟨rfl,rfl⟩; rfl; exact eq
    have t := (N.holds_dual v (.atom s r b e)).mpr (h.tail.tail _ List.mem_cons_self)
    apply (h.tail _ List.mem_cons_self).elim
    simpa only [N.Holds,N.dual,same left,same right] using t
  | source p j src ins =>
    obtain ⟨τ,rfl⟩ := ins
    exact ⟨p,j,src,rfl,v ∘ τ,⟨rfl,τ,rfl,rfl⟩,fun u => h _ List.mem_cons_self
      ((tr_real (R5KFairRegular.matrix src) v τ _).mpr u)⟩
  | good =>
    apply (h _ List.mem_cons_self).elim
    rw [good_real,sm,lg]; exact g.good
  | test t =>
    apply (h _ List.mem_cons_self).elim
    rw [test_real,sm,lg]; exact g.tests _
  | weak sub _ ih => exact ih sm lg (fun _ m => h _ (sub m))
  | both _ _ ih jh =>
    have t := h _ List.mem_cons_self
    rw [N.Holds,if_pos rfl] at t
    rcases not_and_or.mp t with u|u
    · obtain ⟨p,j,b,r,τ,k,m⟩ := ih sm lg (h.tail.cons u)
      exact ⟨p,j,b,.inl r,τ,.inl ⟨u,k⟩,m⟩
    obtain ⟨p,j,b,r,τ,k,m⟩ := jh sm lg (h.tail.cons u)
    exact ⟨p,j,b,.inr r,τ,.inr ⟨u,k⟩,m⟩
  | left _ ih => exact ih sm lg (h.tail.cons (fun e => h _ List.mem_cons_self (.inl e)))
  | right _ ih => exact ih sm lg (h.tail.cons (fun e => h _ List.mem_cons_self (.inr e)))
  | ex x _ ih =>
    apply ih sm lg (h.tail.cons ?_)
    rw [N.holds_inst]; exact fun e => h _ List.mem_cons_self ⟨v x,e⟩
  | all _ ih =>
    have t := h _ List.mem_cons_self
    rw [N.Holds,if_neg (by decide)] at t
    obtain ⟨x,e⟩ := not_forall.mp t
    have r := ih (v := extend v x) sm lg (Miss.cons (by
      intro A m
      obtain ⟨C,j,rfl⟩ := List.mem_map.mp m
      rw [N.holds_map]; exact h.tail _ j) e)
    obtain ⟨p,j,b,r,τ,k,m⟩ := r
    exact ⟨p,j,b,r,τ,⟨x,e,k⟩,m⟩
  | cut A _ _ ih jh =>
    by_cases t : N.Holds V v A
    · obtain ⟨p,j,b,r,τ,k,m⟩ := jh sm lg (h.cons (by rw [N.holds_dual]; exact not_not.mpr t))
      exact ⟨p,j,b,.inr r,τ,.inr ⟨t,k⟩,m⟩
    obtain ⟨p,j,b,r,τ,k,m⟩ := ih sm lg (h.cons t)
    exact ⟨p,j,b,.inl r,τ,.inl ⟨t,k⟩,m⟩

def start (s l : U) (b : Bool) := if b then l else s

theorem goal_iff (V : Relation U) (Q : Declared.Order) (v : Bool → U) :
    N.Holds V v (goal Q) ↔ ∃ x, R4Logic.root V Q x := by
  obtain ⟨P,e,_,t⟩ := goal_witness V Q v
  rw [e,N.Holds,if_pos rfl,← t]

theorem failure (g : Guards V s l) (d : Tree F false true [goal Q])
    (r : ¬∃ x, R4Logic.root V Q x) : Failure V d (start s l) := by
  apply walk g d rfl rfl
  intro A m; obtain rfl := List.mem_singleton.mp m
  exact fun h => r ((goal_iff ..).mp h)

theorem local_root (g : Guards V s l) (d : Tree F false true [goal Q])
    (ok : ∀ p ∈ F, Source.Base p → Used p d → ∀ τ, Route V p τ d (start s l) → Real V τ p) :
    ∃ x, R4Logic.root V Q x := by
  by_contra n
  obtain ⟨p,j,b,h,τ,k,m⟩ := failure g d n
  exact m (ok p j b h τ k)

structure Formed (V : Relation U) : Prop where
  wf : WellFounded (Mem V)
  ext : ∀ {x y}, (∀ t, Mem V t x ↔ Mem V t y) → x = y
  pair : ∀ x y, ∃ z, Graph.Double V z x y
  union_set : ∀ x, ∃ z, ∀ y, Mem V y z ↔ ∃ t, Mem V t x ∧ Mem V y t
  sep : ∀ {q : Formula}, Matrix true q → ¬q.free false 2 → ∀ τ, Real V τ (.ex 2 (Source.sep q))

theorem Formed.add (h : Formed V) (z y : U) : ∃ t, ∀ u, Mem V u z ∨ u = y → Mem V u t := by
  obtain ⟨a,e⟩ := h.pair y y
  obtain ⟨b,f⟩ := h.pair z a
  obtain ⟨t,r⟩ := h.union_set b
  refine ⟨t,fun u m => (r _).mpr ?_⟩
  rcases m with m|rfl
  · exact ⟨z,(f _).mpr (.inl rfl),m⟩
  exact ⟨a,(f _).mpr (.inr rfl),(e _).mpr (.inl rfl)⟩

theorem Formed.augment (h : Formed V) (R : U → U → Prop) (S : Set U) (fin : S.Finite)
    (tot : ∀ x ∈ S, ∃ y, R x y) (z : U) :
    ∃ t, (∀ u, Mem V u z → Mem V u t) ∧ ∀ x ∈ S, ∃ y, Mem V y t ∧ R x y := by
  induction S, fin using Set.Finite.induction_on with
  | empty => exact ⟨z,fun _ m => m,by simp⟩
  | @insert a S _ _ ih =>
    obtain ⟨b,j,k⟩ := ih (fun x m => tot x (Set.mem_insert_of_mem _ m))
    obtain ⟨y,e⟩ := tot a (Set.mem_insert _ _)
    obtain ⟨t,r⟩ := h.add b y
    refine ⟨t,fun u m => r u (.inl (j u m)),?_⟩
    intro x m; rcases Set.mem_insert_iff.mp m with rfl|m
    · exact ⟨_,r _ (.inr rfl),e⟩
    obtain ⟨u,v,w⟩ := k x m
    exact ⟨u,r _ (.inl v),w⟩

def hit (V : Relation U) (τ : ℕ → U) (q : Formula) (x y : U) :=
  Real V (update (update τ 0 x) 1 y) q

def Gap (V : Relation U) (τ : ℕ → U) (q : Formula) :=
  (∀ x, Mem V x (τ 2) → ∃ y, hit V τ q x y) ∧
    ∀ z, Set.Infinite {x | Mem V x (τ 2) ∧ ¬∃ y, Mem V y z ∧ hit V τ q x y}

theorem Formed.only (h : Formed V) {τ : ℕ → U} (b : Source.Base p) (n : ¬Real V τ p) :
    ∃ q, p = Schema.collect q ∧ Matrix true q ∧ ¬q.free false 3 ∧ Gap V τ q := by
  cases b with
  | ext => exact (n ((Small.spec _).mpr fun r => h.ext r)).elim
  | pair =>
    obtain ⟨z,e⟩ := h.pair (τ 0) (τ 1)
    exact (n ⟨z,by simpa [Small.spec] using e⟩).elim
  | union =>
    obtain ⟨z,e⟩ := h.union_set (τ 0)
    exact (n ⟨z,by simpa [Small.spec] using e⟩).elim
  | separate m f => exact (n (h.sep m f τ)).elim
  | induction m f =>
    rw [Real,Schema.foundation_real m f] at n
    exact (n fun step x => h.wf.induction x step).elim
  | @collect q m f =>
    rw [Real,Schema.collect_real m f,Collected,Classical.not_imp] at n
    refine ⟨q,rfl,m,f,n.1,fun z fin => ?_⟩
    obtain ⟨t,j,k⟩ := h.augment (hit V τ q) _ fin (fun x a => n.1 x a.1) z
    apply n.2; refine ⟨t,fun x a => ?_⟩
    by_cases e : ∃ y, Mem V y z ∧ hit V τ q x y
    · obtain ⟨y,l,r⟩ := e; exact ⟨y,j y l,r⟩
    exact k x ⟨a,e⟩

theorem obstruction (g : Guards V s l) (h : Formed V) (d : Tree F false true [goal Q])
    (r : ¬∃ x, R4Logic.root V Q x) : ∃ q, Schema.collect q ∈ F ∧ Used (Schema.collect q) d ∧
      Matrix true q ∧ ¬q.free false 3 ∧ ∃ τ, Route V (Schema.collect q) τ d (start s l) ∧ Gap V τ q := by
  obtain ⟨p,j,b,u,τ,k,n⟩ := failure g d r
  obtain ⟨q,rfl,m,f,t⟩ := h.only b n
  exact ⟨q,j,u,m,f,τ,k,t⟩

end R5KRootReview
