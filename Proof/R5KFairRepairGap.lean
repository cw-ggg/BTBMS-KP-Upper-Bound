import R5KFairCutTrace
set_option autoImplicit false
noncomputable section
namespace R5KFairRepair
open Function R5KFairCompile R5KLogic R5KLowerGap R5KFairMobilePairs R5KFairCutTrace
open R5KFairMobile (Point Pairs om)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KFairAudit R5KFairSimultaneous
open R5KFairMobilePairs.Raw
variable {S : Set U} {η : ℕ → U} {p : Formula} {n : ℕ}
local notation "W" => R5KFairOrdinal.V

def basicErrors (S : Set U) (k : ℕ) := {j | ¬(Mem W j k ↔ base j ∈ S)}

theorem remove (k a : ℕ) : ∃ l, ∀ j, Mem W j l ↔ Mem W j k ∧ j ≠ a := by
  have h : ∃ z, Deletes (base k) (base a) z := by
    by_contra no
    obtain ⟨_,h,_⟩ := (delete_iff ..).mp no
    cases h
  obtain ⟨z,f⟩ := h
  cases d : z.val.head with
  | inl l =>
    refine ⟨l,fun j => ?_⟩
    simpa only [base_subset l z d,base_mem,Ne,base_inj] using f (base j)
  | inr q =>
    have m : Mem V (base a) z := .inl (by rw [d]; exact prior_pure _ _)
    exact ((f _).mp m).2 rfl |>.elim

theorem exact_basic {k : ℕ} (f : (basicErrors S k).Finite) :
    ∃ l, ∀ j, Mem W j l ↔ base j ∈ S := by
  suffices ∀ E : Set ℕ, E.Finite → ∀ l, basicErrors S l ⊆ E → ∃ u, ∀ j, Mem W j u ↔ base j ∈ S from
    this _ f k Set.Subset.rfl
  intro E fin
  induction E, fin using Set.Finite.induction_on with
  | empty => exact fun l sub => ⟨l,fun j => not_not.mp fun e => sub (show j ∈ basicErrors S l from e)⟩
  | @insert a E _ _ ih =>
    intro l sub
    have eq (j : ℕ) (ne : j ≠ a) (out : j ∉ E) : Mem W j l ↔ base j ∈ S := by
      by_contra h
      exact out ((Set.mem_insert_iff.mp (sub (show j ∈ basicErrors S l from h))).resolve_left ne)
    by_cases m : base a ∈ S
    · obtain ⟨t,d⟩ := R5KFairOrdinal.pair a a
      obtain ⟨u,h⟩ := Raw.binary t l
      apply ih u
      intro j err; by_contra out; apply err
      by_cases e : j = a
      · subst j; exact iff_of_true ((h _).mpr (.inl ((d _).mpr (.inl rfl)))) m
      rw [h,d j,or_self,or_iff_right e,eq j e out]
    obtain ⟨u,h⟩ := remove l a
    apply ih u
    intro j err; by_contra out; apply err
    by_cases e : j = a
    · subst j; simp [h,m]
    rw [h,and_iff_left e,eq j e out]

def OldHard (S : Set U) := (∃ j, base j ∉ S) ∧ ∀ k, (basicErrors S k).Infinite

theorem old_iff : OldGap S ↔ OldHard S := by
  refine and_congr_right fun _ => ⟨fun h _ f => h (exact_basic f),?_⟩
  rintro h ⟨k,a⟩
  exact h k (Set.finite_empty.subset fun j e => (e (a j)).elim)

def inside (S : Set U) (q : Point) (y : U) := {x ∈ Tail S y | prior x.val q}

def LayerHard (η : ℕ → U) (p : Formula) := ∃ q y, (η 1).val.head = .inr q ∧
  prior y.val q ∧ ¬Real (update η 0 y) p ∧ ∀ z, ¬Mem V y z →
    {x ∈ inside (picked η p) q y | ¬Mem V x z}.Infinite

theorem layer_hard {q : Point} {y : U} (h : (η 1).val.head = .inr q)
    (a : (Tail (picked η p) y).Infinite) (z : U) (r : ¬Mem V y z) :
    {x ∈ inside (picked η p) q y | ¬Mem V x z}.Infinite := by
  have f := (Finset.finite_toSet (η 1).val.kids.toFinset).preimage
    (f := fun x : U => x.val) Subtype.val_injective.injOn
  have b := thin_tail (S := {x | Mem V x z}) (z:=z) (y:=y) (fun _ => Iff.rfl) r
  apply (a.sdiff (f.union b)).mono
  rintro x ⟨t,k⟩
  have m := (show rel x.val (η 1).val from t.1.1).resolve_right
    (fun j => k (.inl (List.mem_toFinset.mpr j)))
  rw [h] at m
  exact ⟨⟨t,m⟩,fun j => k (.inr ⟨j,t.2⟩)⟩

theorem hard_iff : Missing η p ↔ OldHard (picked η p) ∨
    (¬OldHard (picked η p) ∧ LayerHard η p) := by
  rw [precise,old_iff]
  constructor
  · intro h
    by_cases a : OldHard (picked η p)
    · exact .inl a
    obtain ⟨q,y,k,t,l,b⟩ := h.resolve_left a
    exact .inr ⟨a,q,y,k,t,l,layer_hard k b⟩
  rintro (h|⟨_,q,y,k,t,l,b⟩)
  · exact .inl h
  exact .inr ⟨q,y,k,t,l,(b y (wf.irrefl.irrefl y)).mono fun _ e => e.1.1⟩

theorem restrict_basic (x : U) (k : ℕ) : ∃ l, ∀ j, Mem W j l ↔ Mem V (base j) x ∧ Mem W j k := by
  cases h : x.val.head with
  | inr q =>
    exact ⟨k,fun j => (and_iff_right (show Mem V (base j) x from .inl (by rw [h]; exact prior_pure _ _))).symm⟩
  | inl i =>
    have f : ¬(bel 0 4).free false 2 := by simp [bel, Formula.free]
    have t := R5KFairOrdinal.separate (.mem 0 4) f (fun u => if u = 1 then i else k)
    rw [R5KFairOrdinal.Real,Source.sep_real f,real_select f] at t
    obtain ⟨z,b⟩ := t
    refine ⟨z,fun j => ?_⟩
    rw [base_subset i x h]
    simpa [bel,Formula.Real,Mem] using b j

theorem basic_reject (h : OldHard (picked η p)) :
    ∃ i, Mem V (base i) (η 1) ∧ ¬Real (update η 0 (base i)) p := by
  by_contra! a
  cases d : (η 1).val.head with
  | inr q =>
    obtain ⟨i,t⟩ := h.1
    have m : Mem V (base i) (η 1) := .inl (by rw [d]; exact prior_pure _ _)
    exact t ⟨m,a i m⟩
  | inl k =>
    apply (old_iff.mpr h).2
    exact ⟨k,fun j => (base_subset _ _ d j).symm.trans
      ⟨fun m => ⟨m,a j m⟩,fun m => m.1⟩⟩

def errors (η : ℕ → U) (p : Formula) (z : U) :=
  {x | Mem V x (η 1) ∧ ¬(Mem V x z ↔ Real (update η 0 x) p)}

def Guard (η : ℕ → U) (p : Formula) (y : U) := Mem V y (η 1) ∧ ¬Real (update η 0 y) p ∧
  ∀ z, ¬Mem V y z → (errors η p z).Infinite

/-- The errors need only be counted *inside the input*. -/
theorem guard_iff : Missing η p ↔ ∃ y, Guard η p y := by
  constructor
  · intro h
    rcases hard_iff.mp h with a|⟨_,q,y,k,b,r,g⟩
    · obtain ⟨i,m,e⟩ := basic_reject a
      refine ⟨base i,m,e,fun z no f => ?_⟩
      cases d : z.val.head with
      | inr q => exact no (.inl (by rw [d]; exact prior_pure _ _))
      | inl k =>
        obtain ⟨l,u⟩ := restrict_basic (η 1) k
        apply a.2 l
        have inj : Injective R5KFairMobilePairs.base := fun _ _ j => base_inj.mp j
        apply (f.preimage inj.injOn).subset
        intro j err
        have yes : Mem V (base j) (η 1) := by
          by_contra b
          apply err; rw [u]; simp [b,picked]
        refine ⟨yes,fun eq => err ?_⟩
        rw [u,← base_subset k z d j,eq]; rfl
    refine ⟨y,.inl (by rw [k]; exact b),r,fun z no => (g z no).mono ?_⟩
    rintro x ⟨⟨⟨m,_⟩,_⟩,a⟩
    exact ⟨m.1,fun e => a (e.mpr m.2)⟩
  rintro ⟨y,m,r,g⟩ z
  by_contra! h
  apply g z (fun e => r ((h y).mp e).2)
  apply Set.finite_empty.subset
  intro x a
  exact (a.2 ((h x).trans (and_iff_right a.1))).elim

end R5KFairRepair
