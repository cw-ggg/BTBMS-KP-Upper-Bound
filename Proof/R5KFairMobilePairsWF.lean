import R5KFairMobilePairsTrace
set_option autoImplicit false
noncomputable section
namespace R5KFairMobilePairs
open Function R5KFairCompile R5KLogic R5KLowerGap R5KFairMobile Point
open R5KLowerRestart.FairRun (X)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open Raw
abbrev base (n : ℕ) : U := ⟨_,base_ok n⟩
variable {x y : U}
@[simp] theorem mem_base (t : U) (i : ℕ) : Mem V t (base i) ↔
    ∃ j, t = base j ∧ Mem R5KFairOrdinal.V j i := by
  change rel _ (Raw.pure i) ↔ _
  rw [rel_pure]; exact exists_congr fun _ => and_congr (by rw [Subtype.ext_iff]) Iff.rfl
@[simp] theorem base_inj {i j : ℕ} : base i = base j ↔ i = j := by
  rw [Subtype.ext_iff]; simp [Raw.pure]
@[simp] theorem base_mem (i j : ℕ) : Mem V (base i) (base j) ↔ Mem R5KFairOrdinal.V i j := by simp

theorem baseAcc (i : ℕ) : Acc (Mem V) (base i) := by
  induction i using R5KFairOrdinal.wf.induction with
  | h i ih =>
    constructor; intro t e; obtain ⟨j,rfl,m⟩ := (mem_base ..).mp e; exact ih j m

def value (p : Point) := p.val

theorem acc_aux (x : U) (d : ∀ p ∈ x.val.pts, ∀ t : U, prior t.val p → Acc (Mem V) t) :
    Acc (Mem V) x := by
  rcases x with ⟨x,v,f⟩
  change ∀ p ∈ x.pts, _ at d
  induction v with
  | build a l _ _ _ ih =>
    constructor; intro t m
    change rel t.val (pack a l) at m; rw [rel,head_pack,kids_pack] at m
    rcases m with m|m
    · rcases a with i|p
      · obtain ⟨j,e,_⟩ := m; rw [show t = base j from Subtype.ext e]; exact baseAcc j
      exact d p (by rw [pts_pack]; exact List.mem_append_right _ List.mem_cons_self) t m
    have r : t.val.pts ⊆ (pack a l).pts := kid_sub (by rw [kids_pack]; exact m)
    exact ih _ m t.property.2 (fun _ h => d _ (r h))

theorem wf : WellFounded (Mem V) := by
  have go (p : Point) (j : p.key.names = []) (x : U) (d : prior x.val p) : Acc (Mem V) x := by
    induction p using (Ordinal.lt_wf.onFun (f := value)).induction generalizing x with
    | h p ih =>
      apply acc_aux; intro q m
      have t := x.property.2 _ m
      have e : q.key = p.key := by rw [show q.key = ⟨[]⟩ from by rw [← t],show p.key = ⟨[]⟩ from by rw [← j]]
      exact ih q (by change q.val < p.val; simpa only [Point.lt,e,lt_self_iff_false,true_and,false_or] using d _ m) t
  exact ⟨fun x => acc_aux x (fun p m => go p (x.property.2 p m))⟩

theorem base_subset (i : ℕ) (v : U) (a : v.val.head = .inl i) (j : ℕ) :
    Mem V (base j) v ↔ Mem R5KFairOrdinal.V j i := by
  change rel (Raw.pure j) v.val ↔ _
  have n : Raw.pure j ∉ v.val.kids := fun m => (v.property.1.data _ m).2.1 rfl
  rw [rel,a,or_iff_left n]; simp [within,Raw.pure]

theorem head_eq (h : ∀ t, Mem V t x ↔ Mem V t y) : x.val.head = y.val.head := by
  have sub {x y : U} (r : ∀ t, Mem V t x → Mem V t y) {p q : Point}
      (e : x.val.head = .inr p) (d : y.val.head = .inr q) : p ≤ q := by
    by_contra! l
    obtain ⟨i,m⟩ := Infinite.exists_notMem_finset (y.val.kids.map fun t => t.head.elim id (fun _ => 0)).toFinset
    have fq : q.key.names = [] := y.property.2 _ (head_sub _ (by rw [d]; exact List.mem_cons_self))
    let u : U := ⟨pack (.inl i) [cap q],.build _ _ (by simp) (by simpa using leaf_ok (.inr q))
      (by simp [Raw.extra,within,pts,cap,Raw.pure]),by simp [Raw.fixed,pts_pack,pts,fq]⟩
    have t := r u (show rel u.val x.val from .inl (by rw [e]; simpa [within,u,prior,pts_pack,pts] using l))
    change rel u.val y.val at t; rw [rel,d] at t
    rcases t with t|t
    · exact lt_irrefl _ (t q List.mem_cons_self)
    exact m (List.mem_toFinset.mpr (List.mem_map_of_mem (f := fun t : Raw => t.head.elim id (fun _ => 0)) t))
  have diff {x y : U} (r : ∀ t, Mem V t x → Mem V t y) {p : Point} {i : ℕ}
      (e : x.val.head = .inr p) (d : y.val.head = .inl i) : False := by
    have t := r (base i) (show rel _ _ from .inl (by rw [e]; exact prior_pure i p))
    exact R5KFairOrdinal.wf.irrefl.irrefl i ((base_subset i y d i).mp t)
  cases i : x.val.head <;> cases j : y.val.head
  · exact congrArg Sum.inl (R5KFairOrdinal.ext fun t => ((base_subset _ _ i t).symm.trans
      (h (base t))).trans (base_subset _ _ j t))
  · exact (diff (fun t => (h t).mpr) j i).elim
  · exact (diff (fun t => (h t).mp) i j).elim
  exact congrArg Sum.inr (le_antisymm (sub (fun t => (h t).mp) i j) (sub (fun t => (h t).mpr) j i))

theorem ext (h : ∀ t, Mem V t x ↔ Mem V t y) : x = y := by
  have sub {x y : U} (r : ∀ t, Mem V t x ↔ Mem V t y) : x.val.kids ⊆ y.val.kids := by
    intro t m
    have d : rel t y.val := (r ⟨t,x.property.kid m⟩).mp (.inr m)
    exact d.resolve_left (by rw [← head_eq r]; exact (x.property.1.data _ m).2.2)
  have e := List.Pairwise.eq_of_mem_iff x.property.1.ord y.property.1.ord
    (fun _ => ⟨fun m => sub h m,fun m => sub (fun t => (h t).symm) m⟩)
  exact Subtype.ext ((pack_self x.val).symm.trans (by rw [e,head_eq h,pack_self]))

theorem pair (x y : U) : ∃ z, Graph.Double V z x y := by
  obtain ⟨z,d,r⟩ := Raw.pair x.property y.property
  exact ⟨⟨z,d⟩,fun t => by rw [Subtype.ext_iff,Subtype.ext_iff]; exact r t.val⟩

theorem union_set (x : U) : ∃ z, ∀ t, Mem V t z ↔ ∃ b, Mem V b x ∧ Mem V t b := by
  obtain ⟨z,d,r⟩ := Raw.union_set x.property
  refine ⟨⟨z,d⟩,fun t => (r t.val t.property).trans ?_⟩
  exact ⟨fun ⟨b,h,m,k⟩ => ⟨⟨b,h⟩,m,k⟩,fun ⟨b,m,k⟩ => ⟨_,b.property,m,k⟩⟩
end R5KFairMobilePairs
