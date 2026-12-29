import R5KFairRegularTrace
/-! Relativise the object quantifiers using only membership. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairRegular
open R5KFairCompile hiding member
open Function R5KLogic R5KLowerGap R5KFairFamilies
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KLowerRestart.FairRun (X graph)

variable {α β : Type} {σ : α → U} {x : Obj} {A : N α}

def out (σ : α → U) := Subtype.val ∘ σ

theorem incoming : (∃ y, E x y) ↔ Reg x := by
  refine ⟨fun ⟨_,h⟩ => h.1.inv h.2,fun t => ?_⟩
  obtain ⟨y,r⟩ := pair ⟨x,t⟩ ⟨x,t⟩
  exact ⟨y.val,y.property,(r _).mpr (.inl rfl)⟩

def guardN (s : Bool) (i : α) : N α := .quant s (.atom s false (some i) none)

noncomputable def restrictN : {α : Type} → N α → N α
  | _, .atom b e x y => .atom b e x y
  | _, .bin s P Q => .bin s (restrictN P) (restrictN Q)
  | _, .quant s P => .quant s (.bin s (guardN s none) (restrictN P))

theorem dual_restrict (A : N α) : (restrictN A).dual = restrictN A.dual := by
  induction A <;> simp_all only [restrictN,guardN,N.dual]

theorem map_restrict (A : N α) (f : α → β) : (restrictN A).map f = restrictN (A.map f) := by
  induction A generalizing β <;> simp_all only [restrictN,guardN,N.map,Option.map_some,Option.map_none]

theorem depth_restrict (A : N α) : (restrictN A).depth ≤ 3*A.depth := by
  induction A <;> simp_all only [restrictN,N.depth,guardN] <;> omega

theorem holds_restrict (σ : α → U) (A : N α) :
    N.Holds ambient (out σ) (restrictN A) ↔ N.Holds V σ A := by
  induction A with
  | atom b e x y =>
    cases b <;> cases e <;> simp [restrictN,N.Holds,sign,Mem,ambient,Columns.ambient,Columns.E,family,out,V,Subtype.val_inj,(σ y).property]
  | bin s P Q ih jh => cases s <;> simp [restrictN,N.Holds,ih,jh]
  | quant s P ih =>
    have step (x : U) : N.Holds ambient (extend (out σ) x.val) (restrictN P) ↔
        N.Holds V (extend σ x) P := by
      have e : extend (out σ) x.val = out (extend σ x) := by funext i; cases i <;> rfl
      rw [e,ih]
    cases s
    · change (∀ x, (∀ y, ¬E x y) ∨ N.Holds ambient (extend (out σ) x) (restrictN P)) ↔
        ∀ x, N.Holds V (extend σ x) P
      constructor
      · intro h x
        apply (step x).mp
        exact (h x.val).resolve_left (fun a => (incoming.mpr x.property).elim (fun y m => a y m))
      intro h x
      by_cases t : Reg x
      · exact .inr ((step ⟨x,t⟩).mpr (h _))
      exact .inl (fun y m => t (incoming.mp ⟨y,m⟩))
    change (∃ x, (∃ y, E x y) ∧ N.Holds ambient (extend (out σ) x) (restrictN P)) ↔
      ∃ x, N.Holds V (extend σ x) P
    exact ⟨fun ⟨x,r,h⟩ => ⟨⟨x,incoming.mp r⟩,(step _).mp h⟩,
      fun ⟨x,h⟩ => ⟨x.val,incoming.mpr x.property,(step _).mpr h⟩⟩

theorem bounded_ambient (σ : α → U) (m : A.SmallN) :
    N.Holds ambient (out σ) A ↔ N.Holds V σ A := by
  induction m with
  | @atom _ s r x y => exact holds_restrict σ (.atom s r x y)
  | bin s t ih jh => simp only [N.Holds,ih,jh]
  | @guard α s i P _ ih =>
    have step (x : U) : N.Holds ambient (extend (out σ) x.val) P ↔ N.Holds V (extend σ x) P := by
      have e : extend (out σ) x.val = out (extend σ x) := by funext j; cases j <;> rfl
      rw [e,ih]
    cases s
    · change (∀ x, ¬E x (σ i).val ∨ N.Holds ambient (extend (out σ) x) P) ↔
        ∀ x, ¬Mem V x (σ i) ∨ N.Holds V (extend σ x) P
      simp only [or_iff_not_imp_left,not_not]
      exact ⟨fun h x e => (step x).mp (h _ ⟨(σ i).property,e⟩),
        fun h x e => (step ⟨x,e.1.inv e.2⟩).mpr (h _ e.2)⟩
    change (∃ x, E x (σ i).val ∧ N.Holds ambient (extend (out σ) x) P) ↔
      ∃ x, Mem V x (σ i) ∧ N.Holds V (extend σ x) P
    exact ⟨fun ⟨x,e,h⟩ => ⟨⟨x,e.1.inv e.2⟩,e.2,(step _).mp h⟩,
      fun ⟨x,e,h⟩ => ⟨x.val,⟨(σ i).property,e⟩,(step _).mpr h⟩⟩

end R5KFairRegular
