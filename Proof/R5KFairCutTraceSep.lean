import R5KFairCutTraceChoice
set_option autoImplicit false
noncomputable section
namespace R5KFairCutTrace
open Function R5KFairCompile R5KLogic R5KLowerGap R5KFairMobilePairs
open R5KFairMobile (Point Pairs Board startBoard om)
open R5KLowerRestart.FairRun (X graph)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KFairAudit R5KFairSimultaneous R5KFairSelect
open R5KWorlds (rank)
variable {α : Type} {w v u : World} {o : OrderD} {ρ : Valuation} {Q : Declared.Order}
  {i L m k n q : ℕ} {f g : X → X} {x : X} {A : N α} {σ : α → U} {τ : α → Obj}
  {a c : α} {F : Set Formula} {Γ : List (N α)} {s : Site} {r : List Bool}
open R5KFairMobilePairs.Raw
variable {S : Set U} {y z : U} {η : ℕ → U} {p : Formula}

def Represents (S : Set U) := ∃ z, ∀ x, Mem V x z ↔ x ∈ S

def Tail (S : Set U) (y : U) : Set U := {x | x ∈ S ∧
  ∃ q ∈ x.val.pts, ∀ p ∈ y.val.pts, p ≤ q}

def OldGap (S : Set U) := (∃ i, base i ∉ S) ∧
  ¬∃ k, ∀ i, Mem R5KFairOrdinal.V i k ↔ base i ∈ S

def Gap (S : Set U) := OldGap S ∨ ∃ y ∉ S, (Tail S y).Infinite

theorem finite_add {a : Head} (h : ok (leaf a)) (b : ∀ x : U, within a x.val → x ∈ S)
    (f : {x : U | x ∈ S ∧ ¬within a x.val}.Finite) : Represents S := by
  obtain ⟨z,e⟩ := finite_column _ f
  obtain ⟨r,i,d⟩ := Raw.merge h z.property
  refine ⟨⟨_,i⟩,fun x => ?_⟩
  change rel _ r ↔ _; rw [d,show rel x.val z.val ↔ _ from e x]
  change (within a x.val ∨ x.val ∈ ([] : List Raw)) ∨ (x ∈ S ∧ ¬within a x.val) ↔ _
  rw [or_iff_left List.not_mem_nil]
  have := b x; tauto

theorem thin_tail (h : ∀ x, Mem V x z ↔ x ∈ S) (j : y ∉ S) : (Tail S y).Finite := by
  have g : (z.val.kids.toFinset : Set Raw).Finite := Finset.finite_toSet _
  apply (g.preimage (f := fun x : U => x.val) Subtype.val_injective.injOn).subset
  rintro x ⟨a,q,m,r⟩
  apply List.mem_toFinset.mpr
  have e : rel x.val z.val := (h _).mpr a
  apply e.resolve_left
  intro i
  apply j; apply (h y).mp; left
  cases d : z.val.head with
  | inl k => rw [d] at i; obtain ⟨_,b,_⟩ := i; rw [b] at m; cases m
  | inr p => rw [d] at i; exact fun t l => (r t l).trans_lt (i q m)

theorem gap_negative (b : Gap S) : ¬Represents S := by
  rintro ⟨z,h⟩
  rcases b with ⟨⟨i,r⟩,no⟩|⟨y,j,g⟩
  · cases d : z.val.head with
    | inl k => exact no ⟨k,fun i => ((base_subset _ _ d i).symm.trans (h _))⟩
    | inr p => exact r ((h _).mp (.inl (by rw [d]; exact prior_pure _ _)))
  exact g (thin_tail h j)

theorem omitted_basic (b : ¬Gap S) (i : ℕ) (e : base i ∉ S) : Represents S := by
  have old : ∃ k, ∀ j, Mem R5KFairOrdinal.V j k ↔ base j ∈ S :=
    Classical.byContradiction fun no => b (.inl ⟨⟨i,e⟩,no⟩)
  obtain ⟨k,d⟩ := old
  have f : (Tail S (base i)).Finite := Classical.byContradiction fun g => b (.inr ⟨_,e,g⟩)
  apply finite_add (base_ok k)
  · rintro x ⟨n,h,j⟩; rw [show x = base n from Subtype.ext h]; exact (d _).mp j
  apply f.subset; rintro x ⟨a,n⟩
  by_cases h : x.val.pts = []
  · obtain ⟨j,l⟩ := (pure_iff x.property.1).mp h
    exact (n ⟨j,l,(d _).mpr ((show x = base j from Subtype.ext l) ▸ a)⟩).elim
  obtain ⟨q,m⟩ := List.exists_mem_of_ne_nil _ h
  exact ⟨a,q,m,by intro _ r; cases r⟩

def Peak (x : U) (p : Point) := p ∈ x.val.pts ∧ ∀ q ∈ x.val.pts, q ≤ p

theorem peak (a : ∀ i, base i ∈ S) (e : y ∉ S) : ∃ p, Peak y p := by
  have m : y.val.pts ≠ [] := by
    intro h
    obtain ⟨i,b⟩ := (pure_iff y.property.1).mp h
    exact e ((show y = base i from Subtype.ext b).symm ▸ a i)
  obtain ⟨p,h⟩ := List.exists_mem_of_ne_nil _ m
  obtain ⟨p,h,d⟩ := Finset.exists_max_image y.val.pts.toFinset id ⟨p,List.mem_toFinset.mpr h⟩
  exact ⟨p,List.mem_toFinset.mp h,fun q l => d _ (List.mem_toFinset.mpr l)⟩

theorem gap_iff (proper : ∃ y, y ∉ S) : ¬Represents S ↔ Gap S := by
  refine ⟨fun no => ?_,gap_negative⟩
  by_contra b
  have a : ∀ i, base i ∈ S := fun i => Classical.byContradiction fun e => no (omitted_basic b i e)
  obtain ⟨y,e⟩ := proper
  obtain ⟨p,r⟩ := peak a e
  induction p using (Ordinal.lt_wf.onFun (f := value)).induction generalizing y with
  | h p ih =>
    have low : ∀ x : U, prior x.val p → x ∈ S := by
      intro x m; by_contra j
      obtain ⟨q,d⟩ := peak a j
      have eq : q.key = p.key := by
        rw [show q.key = ⟨[]⟩ from by rw [← x.property.2 q d.1],
          show p.key = ⟨[]⟩ from by rw [← y.property.2 p r.1]]
      have lt : q.val < p.val := by simpa only [Point.lt,eq,lt_self_iff_false,true_and,false_or] using m q d.1
      exact ih q lt x j d
    have f : (Tail S y).Finite := Classical.byContradiction fun g => b (.inr ⟨_,e,g⟩)
    apply no
    have h : ok (cap p) := ⟨leaf_ok _,by simpa [Raw.fixed,pts,cap] using y.property.2 p r.1⟩
    apply finite_add h low
    apply f.subset
    rintro x ⟨m,n⟩
    change ¬prior x.val p at n; unfold prior at n; push Not at n
    obtain ⟨q,l,t⟩ := n
    exact ⟨m,q,l,fun u i => (r.2 u i).trans t⟩

theorem missing_iff : Missing η p ↔ Gap (picked η p) := by
  have e : η 1 ∉ picked η p := fun m => wf.irrefl.irrefl _ m.1
  rw [← gap_iff ⟨_,e⟩]; simp only [Represents, Missing, picked, Set.mem_ofPred_eq, not_exists, not_forall]

/-- Infinitely many such selected objects force a layer in the input,
and the omitted object already lies in the layer itself. -/
theorem tail_inside (inf : (Tail (picked η p) y).Infinite) : ∃ q,
    (η 1).val.head = .inr q ∧ prior y.val q := by
  have g : ((η 1).val.kids.toFinset : Set Raw).Finite := Finset.finite_toSet _
  have e : ¬Tail (picked η p) y ⊆ {x : U | x.val ∈ (η 1).val.kids.toFinset} :=
    fun sub => inf ((g.preimage (f := fun x : U => x.val) Subtype.val_injective.injOn).subset sub)
  obtain ⟨x,⟨a,q,m,r⟩,l⟩ := Set.not_subset.mp e
  have b := (show rel x.val (η 1).val from a.1).resolve_right (fun j => l (List.mem_toFinset.mpr j))
  cases d : (η 1).val.head with
  | inl i => rw [d] at b; obtain ⟨_,u,_⟩ := b; rw [u] at m; cases m
  | inr t => rw [d] at b; exact ⟨t,rfl,fun u j => (r u j).trans_lt (b q m)⟩

theorem precise : Missing η p ↔ OldGap (picked η p) ∨ ∃ q y,
    (η 1).val.head = .inr q ∧ prior y.val q ∧ ¬Real (update η 0 y) p ∧
      (Tail (picked η p) y).Infinite := by
  rw [missing_iff,Gap]; apply or_congr_right
  constructor
  · rintro ⟨y,m,b⟩; obtain ⟨q,h,t⟩ := tail_inside b
    exact ⟨q,y,h,t,fun j => m ⟨.inl (by rwa [h]),j⟩,b⟩
  rintro ⟨q,y,_,_,a,b⟩; exact ⟨y,fun i => a i.2,b⟩
end R5KFairCutTrace
