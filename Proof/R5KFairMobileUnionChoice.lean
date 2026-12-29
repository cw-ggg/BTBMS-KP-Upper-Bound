import R5KFairMobileUnionSource
set_option autoImplicit false
noncomputable section
namespace R5KFairMobileUnion
open Function R5KFairCompile R5KLogic R5KLowerGap R5KFairMobile
open R5KLowerRestart.FairRun (X graph)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KFairAudit R5KFairSimultaneous R5KFairSelect
variable {α : Type} {w v u : World} {o : OrderD} {ρ : Valuation} {Q : Declared.Order}
  {i L m k n q : ℕ} {f g : X → X} {x : X} {A : N α} {σ : α → U} {τ : α → Obj}
  {a c : α} {F : Set Formula} {Γ : List (N α)} {s : Site} {r : List Bool}

/-- Try every predecessor in the well-founded relation before accepting the
new eigenobject. Every basic object belongs to every extra object. -/
def First (σ : α → U) (P : N (Option α)) (y : U) :=
  ¬N.Holds V (R5KLogic.extend σ y) P ∧ ∀ x, Mem V x y → N.Holds V (R5KLogic.extend σ x) P

theorem least {P : N (Option α)} (h : ¬N.Holds V σ (.quant false P)) : ∃ y, First σ P y := by
  rw [N.Holds,if_neg (by decide)] at h
  obtain ⟨y,b⟩ := not_forall.mp h
  induction y using R5KFairMobile.wf.induction with
  | h y ih =>
    by_cases j : ∀ x, Mem V x y → N.Holds V (R5KLogic.extend σ x) P
    · exact ⟨y,b,j⟩
    push Not at j
    obtain ⟨x,a,k⟩ := j; exact ih x a k

/-- Each recursive call retains the very same leaf and substitution. -/
noncomputable def Chosen (s : Site) (η : ℕ → U) : {α : Type} → {a c : α} → {Γ : List (N α)} →
    Tree F a c Γ → List Bool → (α → U) → Prop
  | _,_,_,_, d@(.source ..), r,σ => Path s η d r σ
  | _,_,_,Γ@_, .weak _ d, r,σ | _,_,_,Γ@_, .left d, r,σ | _,_,_,Γ@_, .right d, r,σ
  | _,_,_,Γ@_, .ex _ d, r,σ => FalseAt σ Γ ∧ Chosen s η d r σ
  | _,_,_,Γ@_, .both d e, r,σ | _,_,_,Γ@_, .cut _ d e, r,σ =>
    FalseAt σ Γ ∧ (Chosen s η d (false::r) σ ∨ Chosen s η e (true::r) σ)
  | _,_,_,_, @Tree.all _ _ _ _ Γ P d, r,σ =>
    FalseAt σ (.quant false P :: Γ) ∧ ∃ y, First σ P y ∧ Chosen s η d r (R5KLogic.extend σ y)
  | _,_,_,_, _,_,_ => False

variable {η : ℕ → U} {d : Tree F a c Γ}
theorem Chosen.path (h : Chosen s η d r σ) : Path s η d r σ := by
  induction d generalizing r with
  | ident | refl | subst | good | test => simp [Chosen] at h
  | source => rwa [Chosen] at h
  | weak _ _ ih | left _ ih | right _ ih | ex _ _ ih =>
    rw [Chosen] at h; rw [Path]; exact ⟨h.1,ih h.2⟩
  | both _ _ ih jh | cut _ _ _ ih jh =>
    rw [Chosen] at h; rw [Path]; exact ⟨h.1,h.2.imp (fun e => ih e) (fun e => jh e)⟩
  | all _ ih =>
    rw [Chosen] at h; rw [Path]; obtain ⟨y,_,b⟩ := h.2; exact ⟨h.1,y,ih b⟩

theorem FalseAt.cons {A : N α} (h : FalseAt σ Γ) (n : ¬N.Holds V σ A) : FalseAt σ (A :: Γ) := by
  intro D m; rcases List.mem_cons.mp m with rfl|m; exact n; exact h D m

theorem FalseAt.tail {A : N α} (h : FalseAt σ (A :: Γ)) : FalseAt σ Γ :=
  fun _ m => h _ (List.mem_cons_of_mem _ m)

theorem choose_path (d : Tree F a c Γ) (sm : σ a = base 0) (lg : σ c = base 1) (h : FalseAt σ Γ)
    (r : List Bool) : ∃ s η, Chosen s η d r σ := by
  induction d generalizing r with
  | ident A =>
    exact (h _ (List.mem_cons_of_mem _ List.mem_cons_self) ((N.holds_dual ..).mpr
      (h A List.mem_cons_self))).elim
  | refl => exact (h _ List.mem_cons_self rfl).elim
  | @subst α _ _ x y a b d e s u left right =>
    have eq := not_not.mp (show ¬ σ x ≠ σ y from h _ List.mem_cons_self)
    have same {i j : α} (u : Change x y i j) : σ i = σ j := by
      rcases u with rfl|⟨rfl,rfl⟩; rfl; exact eq
    have t := (N.holds_dual σ (.atom s u b e)).mpr (h.tail.tail _ List.mem_cons_self)
    apply (h.tail _ List.mem_cons_self).elim
    simpa only [N.Holds,N.dual,same left,same right] using t
  | source p j m ins =>
    obtain ⟨τ,rfl⟩ := ins
    refine ⟨(r,p),σ ∘ τ,?_⟩
    rw [Chosen,Path]; exact ⟨h,rfl,τ,rfl,rfl⟩
  | good =>
    apply (h _ List.mem_cons_self).elim
    rw [good_real,sm,lg]; exact good
  | test t =>
    apply (h _ List.mem_cons_self).elim
    rw [test_real,sm,lg]; exact test _
  | weak s _ ih =>
    obtain ⟨_,_,k⟩ := ih sm lg (fun _ m => h _ (s m)) r
    exact ⟨_,_,by rw [Chosen]; exact ⟨h,k⟩⟩
  | both _ _ ih jh =>
    have t := h _ List.mem_cons_self
    rw [N.Holds,if_pos rfl] at t
    rcases not_and_or.mp t with p|p
    · obtain ⟨_,_,k⟩ := ih sm lg (h.tail.cons p) (false::r)
      exact ⟨_,_,by rw [Chosen]; exact ⟨h,.inl k⟩⟩
    obtain ⟨_,_,k⟩ := jh sm lg (h.tail.cons p) (true::r)
    exact ⟨_,_,by rw [Chosen]; exact ⟨h,.inr k⟩⟩
  | left _ ih | right _ ih | ex _ _ ih =>
    obtain ⟨_,_,k⟩ := ih sm lg (h.tail.cons (by
      first | exact fun e => h _ List.mem_cons_self (.inl e)
            | exact fun e => h _ List.mem_cons_self (.inr e)
            | rw [N.holds_inst]; exact fun e => h _ List.mem_cons_self ⟨_,e⟩)) r
    exact ⟨_,_,by rw [Chosen]; exact ⟨h,k⟩⟩
  | all _ ih =>
    obtain ⟨y,b⟩ := least (h _ List.mem_cons_self)
    obtain ⟨_,_,k⟩ := ih (σ := R5KLogic.extend σ y) sm lg (FalseAt.cons (by
      intro A m; obtain ⟨C,j,rfl⟩ := List.mem_map.mp m
      rw [N.holds_map]; exact h.tail _ j) b.1) r
    exact ⟨_,_,by rw [Chosen]; exact ⟨h,y,b,k⟩⟩
  | cut A _ _ ih jh =>
    by_cases t : N.Holds V σ A
    · obtain ⟨_,_,k⟩ := jh sm lg (h.cons (by rw [N.holds_dual]; exact not_not.mpr t)) (true::r)
      exact ⟨_,_,by rw [Chosen]; exact ⟨h,.inr k⟩⟩
    obtain ⟨_,_,k⟩ := ih sm lg (h.cons t) (false::r)
    exact ⟨_,_,by rw [Chosen]; exact ⟨h,.inl k⟩⟩

theorem select (e : Tree F false true [goal Q]) : ∃ s η, Chosen s η e [] init := by
  apply choose_path e rfl rfl
  intro A m
  obtain rfl := List.mem_singleton.mp m
  obtain ⟨P,t,_,a⟩ := goal_witness V Q init
  rw [t]; rintro ⟨x,h⟩
  exact R5KFairMobile.root Q x (congrFun a x ▸ h)
end R5KFairMobileUnion
