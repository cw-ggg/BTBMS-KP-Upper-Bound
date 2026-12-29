import R5KFairMobilePairsBoundary
set_option autoImplicit false
noncomputable section
namespace R5KFairMobilePairs
open Function R5KFairCompile R5KLogic R5KLowerGap R5KFairMobile Point
open R5KLowerRestart.FairRun (X)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded

open R5KLowerRestart.FairRun (graph)
open Raw
variable {x y z : U} {p : Point}

def Deletes (x y z : U) := ∀ t, Mem V t z ↔ Mem V t x ∧ t ≠ y

theorem no_delete (cap : x.val.head = .inr p) (old : prior y.val p) (d : Deletes x y z) : False := by
  have all (j) : Mem V (base j) x := .inl (by rw [cap]; exact prior_pure _ _)
  have notin : ¬Mem V y z := fun m => ((d _).mp m).2 rfl
  cases e : z.val.head with
  | inl i =>
    have j : base i = y := by
      by_contra ne
      exact R5KFairOrdinal.wf.irrefl.irrefl i ((base_subset _ _ e i).mp ((d _).mpr ⟨all i,ne⟩))
    obtain ⟨k,h⟩ := R5KFairOrdinal.pair i i
    have m := (h i).mpr (.inl rfl)
    have ne : base k ≠ y := by
      rw [← j,Ne,base_inj]; rintro rfl; exact R5KFairOrdinal.wf.irrefl.irrefl _ m
    exact (R5KFairOrdinal.wf.asymmetric _ _ m) ((base_subset _ _ e k).mp ((d _).mpr ⟨all k,ne⟩))
  | inr q =>
    have n : y.val.pts ≠ [] := by
      intro h; apply notin; left; rw [e]; intro _ m; rw [h] at m; cases m
    classical
    let s := insert y.val z.val.kids.toFinset
    let l := s.sort (· ≤ ·)
    have mem (t) : t ∈ l ↔ t = y.val ∨ t ∈ z.val.kids := by simp [l,s]
    have data (t) (m : t ∈ l) : ok t ∧ Raw.extra z.val.head t := by
      rcases (mem _).mp m with rfl|m
      · exact ⟨y.property,n,fun b => notin (.inl b)⟩
      exact ⟨z.property.kid m,(z.property.1.data _ m).2⟩
    have h : ok (pack z.val.head l) := by
      refine ⟨.build _ _ (List.sortedLT_iff_pairwise.mp s.sortedLT_sort)
        (fun _ m => (data _ m).1.1) (fun _ m => (data _ m).2),?_⟩
      intro r m; rw [pts_pack] at m
      rcases List.mem_append.mp m with b|b
      · obtain ⟨t,i,k⟩ := List.mem_flatMap.mp b; exact (data t i).1.2 _ k
      exact z.property.hd.2 _ b
    have add : ∀ t : U, Mem V t x ↔ Mem V t ⟨_,h⟩ := by
      intro t
      change _ ↔ rel _ (pack _ _)
      rw [rel,head_pack,kids_pack,mem,← Subtype.ext_iff]
      have m : Mem V y x := .inl (by rw [cap]; exact old)
      have a := d t
      change within z.val.head t.val ∨ t.val ∈ z.val.kids ↔ _ at a
      by_cases eq : t = y
      · subst t; exact iff_of_true m (.inr (.inl rfl))
      rw [or_iff_right eq,a,and_iff_left eq]
    have same := head_eq add
    change x.val.head = (pack z.val.head l).head at same
    rw [head_pack] at same
    exact notin (.inl (by rw [← same,cap]; exact old))

abbrev exceptOne := Formula.neg (.eq 0 4)
abbrev deletion := Formula.ex 2 (Source.sep exceptOne)
theorem delete_mat : Matrix true exceptOne := .neg (.eq 0 4)
theorem delete_free : ¬exceptOne.free false 2 := by simp [Formula.free]
theorem delete_src : Source.Base deletion := .separate delete_mat delete_free

theorem missing_delete (σ : ℕ → U) : Missing σ exceptOne ↔ ¬∃ z, Deletes (σ 1) (σ 4) z := by
  unfold Missing Deletes; push Not
  simp [Real,Formula.Real]

theorem delete_iff (x y : U) : (¬∃ z, Deletes x y z) ↔
    ∃ p, x.val.head = .inr p ∧ prior y.val p := by
  refine ⟨fun n => ?_,fun ⟨_,c,m⟩ ⟨_,d⟩ => no_delete c m d⟩
  by_contra! no
  have layer : ∃ b : U, ∀ t : U, Mem V t b ↔ within x.val.head t.val ∧ t ≠ y := by
    by_cases e : within x.val.head y.val
    · cases a : x.val.head with
      | inr p => rw [a] at e; exact (no p a e).elim
      | inl i =>
        rw [a] at e; obtain ⟨j,d,_⟩ := e
        have eq : y = base j := Subtype.ext d
        let σ : ℕ → U := fun k => if k = 1 then base i else base j
        have h := basic_sep (σ := σ) delete_mat delete_free (by
          intro k; unfold σ; split <;> exact ⟨_,rfl⟩)
        have r := not_not.mp (mt ((sep_iff delete_free).trans (missing_delete σ)).mpr (not_not.mpr h))
        obtain ⟨b,v⟩ := r
        refine ⟨b,fun t => ?_⟩
        simpa [σ,eq,within,Subtype.ext_iff,base] using v t
    refine ⟨⟨_,x.property.hd⟩,fun t => ?_⟩
    change rel t.val (leaf x.val.head) ↔ _
    rw [rel,head,kids,or_iff_left List.not_mem_nil]
    exact (and_iff_left_of_imp (fun h (eq : t = y) => e (eq ▸ h))).symm
  obtain ⟨b,h⟩ := layer
  classical
  let l := x.val.kids.filter (fun t => decide (t ≠ y.val))
  obtain ⟨z,j,r⟩ := Raw.make b.property.hd (b.val.kids ++ l) (by
    intro t m; rcases List.mem_append.mp m with m|m
    · exact ⟨b.property.kid m,(b.property.1.data _ m).2.1⟩
    have k := (List.mem_filter.mp m).1
    exact ⟨x.property.kid k,(x.property.1.data _ k).2.1⟩)
  apply n; refine ⟨⟨z,j⟩,fun t => ?_⟩
  change rel t.val z ↔ rel t.val x.val ∧ t ≠ y
  rw [r,List.mem_append,← or_assoc,← rel,show rel t.val b.val ↔ _ from h t,rel]
  simp only [l,List.mem_filter,decide_eq_true_eq,Ne,Subtype.ext_iff,or_and_right]

theorem delete_failure (σ : ℕ → U) : Failure σ deletion ↔
    ∃ p, (σ 1).val.head = .inr p ∧ prior (σ 4).val p := by
  rw [← delete_iff,← missing_delete]
  exact ⟨fun h => (sep_iff delete_free).mp h.falseAt,.sep _ delete_mat delete_free⟩

variable {w : World} {o : OrderD} {ρ : Valuation} {Q : Declared.Order} {i L : ℕ}

def exampleEnv (j : ℕ) : U := if j = 1 then
  ⟨Raw.cap first,Raw.leaf_ok _,by simp [Raw.fixed,Raw.pts,Point.first,Point.make]⟩
  else R5KFairMobilePairs.empty

theorem example_bad : Failure exampleEnv deletion := by
  apply (delete_failure _).mpr
  exact ⟨first,rfl,prior_pure _ _⟩

theorem concrete (o : OrderD) (L : ℕ) (d : size deletion ≤ L) :
    ∃ ρ w, Lose o ρ w ∧ Pay w (bank L (reserve L)) ∧
      No body o ρ w (tr (out exampleEnv) true deletion) ∧
      Trace body o ρ L (reserve L) w (tr (out exampleEnv) true deletion) ∧
      ∀ p, size (Schema.collect p) ≤ L → ¬p.free false 3 →
        ∀ τ, (∀ j, Avail w (τ j)) → ¬No body o ρ w (tr τ true (Schema.collect p)) := by
  obtain ⟨x,v,l,_,j⟩ := graph.pair (bank L (reserve L + 1))
  let w : World := ⟨v,{x.val},by simpa using (show x.val < v.val from l),{0},0⟩
  let ρ : Valuation := fun _ => Order.succ (Inc o v)
  have loss : Lose o ρ w := fun _ _ => Order.lt_succ _
  have pay : Pay w (bank L (reserve L + 1)) := ⟨_,Finset.mem_singleton_self _,j⟩
  obtain ⟨a,_,t,n,r⟩ := negative delete_src example_bad.falseAt loss pay d (by unfold reserve; omega)
  exact ⟨_,_,t.lose,t.paid,n,r,fun _ sm fr _ av => collect body_low body_full t.lose
    (t.paid.lower (by unfold bank reserve; omega)) sm fr av⟩
end R5KFairMobilePairs
