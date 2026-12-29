import R5KFairMobilePairsDecision
set_option autoImplicit false
noncomputable section
namespace R5KFairMobilePairs
open Function R5KFairCompile R5KLogic R5KLowerGap R5KFairMobile Point
open R5KLowerRestart.FairRun (X)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded

open R5KLowerRestart.FairRun (graph)
open R5KFairOrdinal (Used)

variable {σ : ℕ → U} {p : Formula}

def picked (σ : ℕ → U) (p : Formula) : Set U :=
  {x | Mem V x (σ 1) ∧ Real (update σ 0 x) p}

theorem finite_column (s : Set U) (h : s.Finite) : ∃ z, ∀ x, Mem V x z ↔ x ∈ s := by
  classical
  induction s, h using Set.Finite.induction_on with
  | empty => exact ⟨empty,fun x => iff_of_false (vac x) (Set.notMem_empty x)⟩
  | @insert a s _ _ ih =>
    obtain ⟨z,h⟩ := ih
    obtain ⟨b,d⟩ := pair a a
    obtain ⟨v,k,j⟩ := Raw.merge b.property z.property
    refine ⟨⟨v,k⟩,fun x => (j x.val).trans ?_⟩
    change Mem V x b ∨ Mem V x z ↔ _
    rw [d x,or_self,h,Set.mem_insert_iff]

theorem Missing.infinite (bad : Missing σ p) : (picked σ p).Infinite := by
  intro fin
  obtain ⟨z,h⟩ := finite_column _ fin
  obtain ⟨x,m⟩ := bad z
  exact m (h x)

theorem only_sep (o : OrderD) (src : Source.Base p) (h : ¬Real σ p) : Failure σ p := by
  cases src with
  | ext => exact (h ((Small.spec Small.extension).mpr fun g => ext g)).elim
  | pair =>
    obtain ⟨z,a⟩ := pair (σ 0) (σ 1)
    exact (h ⟨z,by simpa [Small.spec] using a⟩).elim
  | union =>
    obtain ⟨u,r⟩ := union_set (σ 0)
    exact (h ⟨u,by simpa [Small.spec] using r⟩).elim
  | separate m f => exact .sep _ m f ((sep_iff f).mp h)
  | induction m f =>
    apply (h _).elim
    rw [Real,Schema.foundation_real m f]; exact fun step x => wf.induction x step
  | collect m fr => exact (h (real_collect o m fr σ)).elim

variable {α : Type} {a c : α} {F : Set Formula} {Γ : List (R5KLogic.N α)} {v : α → U}
  {Q : Declared.Order}

def Miss (v : α → U) (Γ : List (R5KLogic.N α)) := ∀ A ∈ Γ, ¬N.Holds V v A

theorem Miss.cons {A : R5KLogic.N α} (h : Miss v Γ) (n : ¬N.Holds V v A) : Miss v (A :: Γ) := by
  intro D m; rcases List.mem_cons.mp m with rfl|m; exact n; exact h D m

theorem Miss.tail {A : R5KLogic.N α} (h : Miss v (A :: Γ)) : Miss v Γ :=
  fun _ m => h _ (List.mem_cons_of_mem _ m)

def Defect (d : Tree F a c Γ) := ∃ q, Used (.ex 2 (Source.sep q)) d ∧ .ex 2 (Source.sep q) ∈ F ∧
    Matrix true q ∧ ¬q.free false 2 ∧ ∃ u, Missing u q ∧ (picked u q).Infinite

variable (o : OrderD)
include o

theorem Miss.walk (d : Tree F a c Γ) (sm : v a = base 0) (lg : v c = base 1) (h : Miss v Γ) :
    Defect d := by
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
  | source p j m ins =>
    obtain ⟨τ,rfl⟩ := ins
    have e := only_sep o m (σ := v ∘ τ)
      (fun u => h _ List.mem_cons_self ((tr_real (R5KFairRegular.matrix m) v τ _).mpr u))
    cases e with
    | sep q t f g => exact ⟨q,rfl,j,t,f,_,g,g.infinite⟩
  | good =>
    apply (h _ List.mem_cons_self).elim
    rw [good_real,sm,lg]; exact good
  | test t =>
    apply (h _ List.mem_cons_self).elim
    rw [test_real,sm,lg]; exact test _
  | weak s _ ih => exact ih sm lg (fun _ m => h _ (s m))
  | both _ _ ih jh =>
    have t := h _ List.mem_cons_self
    rw [N.Holds,if_pos rfl] at t
    rcases not_and_or.mp t with p|p
    · obtain ⟨q,r,k⟩ := ih sm lg (h.tail.cons p); exact ⟨q,.inl r,k⟩
    obtain ⟨q,r,k⟩ := jh sm lg (h.tail.cons p); exact ⟨q,.inr r,k⟩
  | left _ ih => exact ih sm lg (h.tail.cons (fun e => h _ List.mem_cons_self (.inl e)))
  | right _ ih => exact ih sm lg (h.tail.cons (fun e => h _ List.mem_cons_self (.inr e)))
  | ex x _ ih =>
    apply ih sm lg (h.tail.cons ?_)
    rw [N.holds_inst]; exact fun e => h _ List.mem_cons_self ⟨v x,e⟩
  | all _ ih =>
    have t := h _ List.mem_cons_self
    rw [N.Holds,if_neg (by decide)] at t
    obtain ⟨x,e⟩ := not_forall.mp t
    apply ih (v := extend v x) sm lg (Miss.cons _ e)
    intro A m
    obtain ⟨C,j,rfl⟩ := List.mem_map.mp m
    rw [N.holds_map]; exact h.tail _ j
  | cut A _ _ ih jh =>
    by_cases t : N.Holds V v A
    · obtain ⟨q,r,k⟩ := jh sm lg (h.cons (by rw [N.holds_dual]; exact not_not.mpr t))
      exact ⟨q,.inr r,k⟩
    obtain ⟨q,r,k⟩ := ih sm lg (h.cons t); exact ⟨q,.inl r,k⟩

theorem defect (d : Tree F false true [goal Q]) : Defect d := by
  apply Miss.walk o d (v := fun b => if b then base 1 else base 0) rfl rfl
  intro A m
  obtain rfl := List.mem_singleton.mp m
  obtain ⟨P,e,_,t⟩ := goal_witness V Q (fun b => if b then base 1 else base 0)
  rw [e]; rintro ⟨x,h⟩
  exact root Q x (congrFun t x ▸ h)

end R5KFairMobilePairs
