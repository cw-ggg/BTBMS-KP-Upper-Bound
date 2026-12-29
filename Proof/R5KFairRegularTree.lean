import R5KFairRegularExit
/-! A direct traversal tracks a genuine occurrence in the given tree. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairRegular
open R5KFairCompile hiding member
open Function R5KLogic R5KLowerGap R5KFairFamilies
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KLowerRestart.FairRun (X graph)

variable {α : Type} {a c : α} {F : Set Formula} {Γ : List (N α)} {σ : α → U}
  {Q : Declared.Order}

noncomputable def Used (p : Formula) : {α : Type} → {a c : α} → {Γ : List (N α)} → Tree F a c Γ → Prop
  | _,_,_,_, .source q _ _ _ => p = q
  | _,_,_,_, .weak _ d | _,_,_,_, .left d | _,_,_,_, .right d | _,_,_,_, .ex _ d
  | _,_,_,_, .all d => Used p d
  | _,_,_,_, .both d e | _,_,_,_, .cut _ d e => Used p d ∨ Used p e
  | _,_,_,_, _ => False

def Miss (σ : α → U) (Γ : List (N α)) := ∀ A ∈ Γ, ¬N.Holds V σ A

theorem Miss.cons {A : N α} (h : Miss σ Γ) (n : ¬N.Holds V σ A) : Miss σ (A :: Γ) := by
  intro D m; rcases List.mem_cons.mp m with rfl|m; exact n; exact h D m

theorem Miss.tail {A : N α} (h : Miss σ (A :: Γ)) : Miss σ Γ :=
  fun _ m => h _ (List.mem_cons_of_mem _ m)

def Defect (d : Tree F a c Γ) := ∃ q, Used (Schema.collect q) d ∧ Schema.collect q ∈ F ∧
    Matrix true q ∧ ¬q.free false 3 ∧ ¬Caps q ∧ ∃ τ, Gap τ q

theorem Miss.walk (d : Tree F a c Γ) (sm : σ a = small) (lg : σ c = large) (h : Miss σ Γ) :
    Defect d := by
  induction d with
  | ident A =>
    exact (h _ (List.mem_cons_of_mem _ List.mem_cons_self) ((N.holds_dual ..).mpr
      (h A List.mem_cons_self))).elim
  | refl => exact (h _ List.mem_cons_self rfl).elim
  | @subst α _ _ x y a b d e s r left right =>
    have eq := not_not.mp (show ¬ σ x ≠ σ y from h _ List.mem_cons_self)
    have same {i j : α} (u : Change x y i j) : σ i = σ j := by
      rcases u with rfl|⟨rfl,rfl⟩; rfl; exact eq
    have t := (N.holds_dual σ (.atom s r b e)).mpr (h.tail.tail _ List.mem_cons_self)
    apply (h.tail _ List.mem_cons_self).elim
    simpa only [N.Holds,N.dual,same left,same right] using t
  | source p j m ins =>
    obtain ⟨τ,rfl⟩ := ins
    obtain ⟨q,rfl,t,f,y,g⟩ := only_collection m (σ := σ ∘ τ)
      (fun u => h _ List.mem_cons_self ((tr_real (matrix m) σ τ _).mpr u))
    exact ⟨q,rfl,j,t,f,y,_,g⟩
  | good =>
    apply (h _ List.mem_cons_self).elim
    rw [good_real,sm,lg]; exact good_reg
  | test t =>
    apply (h _ List.mem_cons_self).elim
    rw [test_real,sm,lg]; exact test_reg _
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
    rw [N.holds_inst]; exact fun e => h _ List.mem_cons_self ⟨σ x,e⟩
  | all _ ih =>
    have t := h _ List.mem_cons_self
    rw [N.Holds,if_neg (by decide)] at t
    obtain ⟨x,e⟩ := not_forall.mp t
    apply ih (σ := extend σ x) sm lg (Miss.cons _ e)
    intro A m
    obtain ⟨C,j,rfl⟩ := List.mem_map.mp m
    rw [N.holds_map]; exact h.tail _ j
  | cut A _ _ ih jh =>
    by_cases t : N.Holds V σ A
    · obtain ⟨q,r,k⟩ := jh sm lg (h.cons (by rw [N.holds_dual]; exact not_not.mpr t))
      exact ⟨q,.inr r,k⟩
    obtain ⟨q,r,k⟩ := ih sm lg (h.cons t); exact ⟨q,.inl r,k⟩

theorem defect (d : Tree F false true [goal Q]) : Defect d := by
  apply Miss.walk d (σ := fun b => if b then large else small) rfl rfl
  intro A m
  obtain rfl := List.mem_singleton.mp m
  obtain ⟨P,e,_,t⟩ := goal_witness V Q (fun b => if b then large else small)
  rw [e]; rintro ⟨x,h⟩
  exact root_reg Q x (congrFun t x ▸ h)

end R5KFairRegular
