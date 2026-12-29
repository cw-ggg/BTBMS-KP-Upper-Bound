import R5KFairOrdinalModel
set_option autoImplicit false
noncomputable section
namespace R5KFairOrdinal
open Function R5KFairCompile R5KLogic R5KLowerGap
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KFairRegular (Columns)
open R5KFairFamilies (Ready)
open R5KLowerRestart.FairRun (X)

def N (i : ℕ) := code (nat_fine i)
def H (i : ℕ) := code (high_fine i)
@[simp] theorem dec_N (i : ℕ) : dec (N i) = num i := dec_code _
@[simp] theorem dec_H (i : ℕ) : dec (H i) = upper i := dec_code _
theorem N_inj : Injective N := fun i j e => block_inj ∅ (by simpa [num] using congrArg dec e)
theorem H_inj : Injective H := fun i j e => block_inj small (by simpa [upper] using congrArg dec e)

theorem n_iff (x : U) (i : ℕ) : Mem V x (N i) ↔ ∃ j < i, N j = x := by
  rw [Mem,V,dec_N,num_mem]; simp only [← dec_N,inj.eq_iff]

theorem zero_iff (x : U) : Mem V x 0 ↔ ∃ i, N i = x := by
  simp only [Mem,V,dec_zero,small_mem,← dec_N,inj.eq_iff]

theorem high_iff (x : U) (i : ℕ) : Mem V x (H i) ↔ Mem V x 0 ∨ ∃ j < i, H j = x := by
  rw [Mem,V,dec_H,upper_mem]; simp only [Mem,V,dec_zero,← dec_H,inj.eq_iff]

theorem one_iff (x : U) : Mem V x 1 ↔ Mem V x 0 ∨ ∃ i, H i = x := by
  simp only [Mem,V,dec_one,dec_zero,large_mem,← dec_H,inj.eq_iff]

theorem empty : Index.Zero V (N 0) := by
  intro x m; obtain ⟨_,l,_⟩ := (n_iff _ _).mp m; omega

theorem next (i : ℕ) : Check.Succ V (N i) (N (i+1)) := by
  intro x; rw [n_iff,n_iff,Nat.exists_lt_succ_right,eq_comm (a := x)]

theorem N_mem (i : ℕ) : Mem V (N i) 0 := (zero_iff _).mpr ⟨_,rfl⟩

theorem numbers : NumberSet V 0 := by
  refine ⟨⟨_,N_mem 0,empty⟩,?_,?_⟩
  · intro x m; obtain ⟨i,rfl⟩ := (zero_iff _).mp m; exact ⟨_,N_mem _,next i⟩
  intro x m; obtain ⟨i,rfl⟩ := (zero_iff _).mp m
  cases i with
  | zero => exact .inl empty
  | succ => exact .inr ⟨_,N_mem _,next _⟩

theorem includes {u : U} (h : NumberSet V u) (i : ℕ) : Mem V (N i) u := by
  induction i with
  | zero =>
    obtain ⟨x,m,e⟩ := h.1
    rw [ext (x := N 0) (y := x) (fun t => iff_of_false (empty t) (e t))]; exact m
  | succ i ih =>
    obtain ⟨x,m,e⟩ := h.2.1 _ ih
    rw [ext (x := N (i+1)) (y := x) (fun t => (next i t).trans (e t).symm)]; exact m

theorem unique_numbers {u : U} (h : NumberSet V u) : u = 0 := by
  apply ext; intro x; rw [zero_iff]
  refine ⟨?_,fun ⟨i,e⟩ => e ▸ includes h i⟩
  induction x using wf.induction with
  | h x ih =>
    intro m; rcases h.2.2 x m with z|⟨i,r,t⟩
    · exact ⟨0,ext (fun y => iff_of_false (empty y) (z y))⟩
    obtain ⟨j,rfl⟩ := ih i ((t i).mpr (.inr rfl)) r
    exact ⟨j+1,ext (fun y => (next j y).trans (t y).symm)⟩

theorem trans_N (i : ℕ) : Head.Trans V (N i) := by
  intro x m y j
  obtain ⟨k,l,rfl⟩ := (n_iff _ _).mp m; obtain ⟨a,b,e⟩ := (n_iff _ _).mp j
  exact (n_iff _ _).mpr ⟨_,b.trans l,e⟩

theorem trans_zero : Head.Trans V 0 := by
  intro x m y j; obtain ⟨i,rfl⟩ := (zero_iff _).mp m; obtain ⟨k,_,e⟩ := (n_iff _ _).mp j
  exact (zero_iff _).mpr ⟨_,e⟩

theorem trans_H (i : ℕ) : Head.Trans V (H i) := by
  intro x m y j; apply (high_iff _ _).mpr
  rcases (high_iff _ _).mp m with m|⟨k,l,rfl⟩
  · exact .inl (trans_zero _ m _ j)
  exact ((high_iff _ _).mp j).imp_right fun ⟨a,b,e⟩ => ⟨a,b.trans l,e⟩

theorem good : NumberSet V 0 ∧ Head.Ord V 1 ∧ ¬Index.Zero V 1 := by
  refine ⟨numbers,⟨?_,?_⟩,fun t => t _ ((one_iff _).mpr (.inl (N_mem 0)))⟩
  · intro x m y j; apply (one_iff _).mpr
    rcases (one_iff _).mp m with m|⟨i,rfl⟩
    · exact .inl (trans_zero _ m _ j)
    exact ((high_iff _ _).mp j).imp_right fun ⟨a,_,e⟩ => ⟨a,e⟩
  intro x m; rcases (one_iff _).mp m with m|⟨i,rfl⟩
  · obtain ⟨a,rfl⟩ := (zero_iff _).mp m; exact trans_N _
  exact trans_H _

theorem no_test (f : U) : ¬Graph.Surj V f 0 1 := by
  intro h
  obtain ⟨k,r⟩ := (decode f).thin.bound
  have q (j : ℕ) : ∃ i ≤ k, Graph.Entry V f (N i) (H (k+1+j)) := by
    obtain ⟨x,z,m,p⟩ := (h.2 _).mp ((one_iff _).mpr (.inr ⟨k+1+j,rfl⟩))
    obtain ⟨y,_,t,d⟩ := h.1.1 _ m
    rw [← (p.injective d).1] at t
    obtain ⟨i,rfl⟩ := (zero_iff _).mp t
    have e : Graph.Entry V f (N i) (H (k+1+j)) := ⟨_,m,p⟩
    have b := entry_iff.mp e; rw [dec_N,dec_H] at b
    have a := r false true i (k+1+j) b
    exact ⟨_,by simp [Close] at a; omega,e⟩
  choose g u v using q
  have t : Injective g := by
    intro i j e
    obtain ⟨_,_,a⟩ := h.1.2 _ (N_mem (g j))
    have d := v i; rw [e] at d
    exact Nat.add_left_cancel (H_inj ((a _ d).trans (a _ (v j)).symm))
  exact Set.infinite_range_of_injective t ((Set.finite_le_nat k).subset (by rintro _ ⟨i,rfl⟩; exact u i))

theorem no_table {u f : U} (h : NumberSet V u) : ¬R4Logic.table V u f := by
  intro t
  obtain ⟨a,r⟩ := union_set f; obtain ⟨b,s⟩ := union_set a
  obtain ⟨k,l⟩ := (decode b).thin.bound
  obtain ⟨_,_,⟨p,m,z,j,d⟩,_⟩ := t.2 _ (includes h (k+1)) _ (includes h (2*k+2))
  obtain ⟨c,_,g,_,e⟩ := d
  have q : Graph.Entry V b (N (k+1)) (N (2*k+2)) :=
    ⟨_,(s _).mpr ⟨_,(r _).mpr ⟨_,m,(e c).mpr (.inl rfl)⟩,(g z).mpr (.inl rfl)⟩,j⟩
  have v := entry_iff.mp q; rw [dec_N,dec_N] at v
  have := l false false _ _ v; unfold Close at this; omega

theorem no_root (Q : Declared.Order) (z : U) : ¬R4Logic.root V Q z := by
  rintro ⟨_,_,_,_,_,_,_,_,n,a,_⟩; exact no_table n a

end R5KFairOrdinal
