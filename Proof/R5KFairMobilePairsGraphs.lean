import R5KFairMobilePairsWF
set_option autoImplicit false
noncomputable section
namespace R5KFairMobilePairs
open Function R5KFairCompile R5KLogic R5KLowerGap R5KFairMobile Point
open R5KLowerRestart.FairRun (X)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded

abbrev Real (σ : ℕ → U) (p : Formula) := p.Real V (fun _ => True) σ (fun _ _ => False)

theorem absolute {p : Formula} (m : Matrix true p) (σ : ℕ → ℕ) :
    Real (base ∘ σ) p ↔ R5KFairOrdinal.Real σ p := by
  symm
  apply Matrix.absolute m (⟨base,fun _ _ e => base_inj.mp e⟩ : ℕ ↪ U) (fun i j => (base_mem i j).symm) _ (fun _ => rfl)
  intro i x h
  obtain ⟨j,rfl,_⟩ := (mem_base ..).mp h
  exact ⟨j,rfl⟩

theorem good : NumberSet V (base 0) ∧ Head.Ord V (base 1) ∧ ¬Index.Zero V (base 1) := by
  have s := absolute Small.good.mat (seed 0 1)
  simp (disch := decide) only [Real,R5KFairOrdinal.Real,Small.spec,comp_apply,seed,update_self,update_of_ne] at s
  exact s.mpr R5KFairOrdinal.good

def Basic (x : U) := ∃ i, x = base i
variable {x y z : U}

theorem Basic.mem (h : Basic y) (m : Mem V x y) : Basic x := by
  obtain ⟨_,rfl⟩ := h; obtain ⟨i,rfl,_⟩ := (mem_base ..).mp m; exact ⟨i,rfl⟩

theorem basic_of_mem (t : ℕ) (miss : ¬Mem V (base t) x)
    (all : ∀ y, Mem V y x → Basic y) : Basic x := by
  have e : x.val.kids = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro u m
    obtain ⟨i,h⟩ := all ⟨u,x.property.kid m⟩ (.inr m)
    exact (x.property.1.data _ m).2.1 (by rw [show u = Raw.pure i from congrArg Subtype.val h]; rfl)
  cases d : x.val.head with
  | inl i => exact ⟨i,Subtype.ext (by rw [← Raw.pack_self x.val,e,d]; rfl)⟩
  | inr p => exact (miss (.inl (by rw [d]; exact Raw.prior_pure _ _))).elim

theorem basic_double (a : Basic x) (b : Basic y) (d : Graph.Double V z x y) : Basic z := by
  obtain ⟨i,rfl⟩ := a; obtain ⟨j,rfl⟩ := b
  obtain ⟨k,h⟩ := R5KFairOrdinal.pair i j
  refine ⟨k,ext fun t => ?_⟩
  simp only [d t,mem_base,h _]; grind

theorem basic_pair (a : Basic x) (b : Basic y) (d : Graph.Pair V z x y) : Basic z := by
  obtain ⟨_,_,i,j,k⟩ := d
  exact basic_double (basic_double a a i) (basic_double a b j) k

abbrev empty := base (R5KFairOrdinal.N 0)
theorem vac : Index.Zero V empty := fun t => Raw.empty t.val

theorem no_pair (x y : U) : ¬Graph.Pair V empty x y := by
  rintro ⟨s,_,_,_,h⟩; exact vac s ((h s).mpr (.inl rfl))

theorem test (x : U) : ¬Graph.Surj V x (base 0) (base 1) := by
  intro h
  have bx : Basic x := by
    refine basic_of_mem (R5KFairOrdinal.N 0) (fun m => ?_) (fun p m => ?_)
    · obtain ⟨_,_,_,r⟩ := h.1.1 empty m; exact no_pair _ _ r
    obtain ⟨i,j,a,r⟩ := h.1.1 p m
    have b := (h.2 j).mpr ⟨i,p,m,r⟩
    exact basic_pair (Basic.mem ⟨0,rfl⟩ a) (Basic.mem ⟨1,rfl⟩ b) r
  obtain ⟨i,rfl⟩ := bx
  have s := absolute Small.surjection.mat (update (seed 0 1) 2 i)
  simp (disch := decide) only [Real,R5KFairOrdinal.Real,Small.spec,comp_apply,seed,update_self,update_of_ne] at s
  exact R5KFairOrdinal.no_test i (s.mp h)

theorem basic_numbers (n : NumberSet V x) : Basic x := by
  have h (y : U) (m : Mem V y x) : ∃ i, y = base (R5KFairOrdinal.N i) := by
    induction y using wf.induction with
    | h y ih =>
      rcases n.2.2 y m with z|⟨j,r,s⟩
      · exact ⟨0,ext fun t => iff_of_false (z t) (vac t)⟩
      obtain ⟨i,rfl⟩ := ih j ((s j).mpr (.inr rfl)) r
      refine ⟨i+1,ext fun t => ?_⟩
      simp only [s t,mem_base,R5KFairOrdinal.next i _]; grind
  refine basic_of_mem 0 (fun m => ?_) (fun y m => ?_)
  · obtain ⟨i,e⟩ := h _ m
    exact R5KFairOrdinal.wf.irrefl.irrefl 0 ((base_inj.mp e).symm ▸ R5KFairOrdinal.N_mem i)
  obtain ⟨_,rfl⟩ := h y m; exact ⟨_,rfl⟩

theorem no_table (n : NumberSet V x) (a : table V x y) : False := by
  have b := basic_numbers n
  have by' : Basic y := by
    refine basic_of_mem (R5KFairOrdinal.N 0) (fun m => ?_) (fun p m => ?_)
    · obtain ⟨_,_,_,_,_,_,_,_,r⟩ := a.1 empty m; exact no_pair _ _ r
    obtain ⟨_,i,_,j,_,k,_,u,v⟩ := a.1 p m
    exact basic_pair (basic_pair (b.mem i) (b.mem j) u) (b.mem k) v
  obtain ⟨i,rfl⟩ := b; obtain ⟨j,rfl⟩ := by'
  have b := absolute (Small.numberSet (by decide : 0 < 1)).mat (fun _ => i)
  have c := absolute (Small.small_table (by decide : 0 < 2) (by decide : 1 < 2)).mat (seed i j)
  simp (disch := decide) only [Real,R5KFairOrdinal.Real,Small.spec,comp_apply,seed,update_self,update_of_ne] at b c
  exact R5KFairOrdinal.no_table (b.mp n) (c.mp a)
theorem root (Q : Declared.Order) (z : U) : ¬R4Logic.root V Q z := by
  rintro ⟨_,_,_,_,_,_,_,_,n,a,_⟩; exact no_table n a
end R5KFairMobilePairs
