import R5KFairEnlargeModel
set_option autoImplicit false
noncomputable section
namespace R5KFairEnlarge
open Function R5KFairCompile R5KLogic R5KLowerGap
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KFairRegular (Columns)
open R5KFairFamilies (Ready)
open R5KLowerRestart.FairRun (X)

open R5KFairOrdinal (Z num upper small block_inj num_mem small_mem upper_mem large_mem)
def N (i : ℕ) := code (nat_fine i)
def H (i : ℕ) := code (high_fine i)
@[simp] theorem dec_N (i : ℕ) : dec (N i) = num i := dec_code _
@[simp] theorem dec_H (i : ℕ) : dec (H i) = upper i := dec_code _
theorem N_inj : Injective N := fun i j e => block_inj ∅ (by simpa [num] using congrArg dec e)
theorem H_inj : Injective H := fun i j e => block_inj small (by simpa [R5KFairOrdinal.upper] using congrArg dec e)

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
  have d := ((ObjF.base false (.var 0)).pair (.base true (.var 0))).mem (decode f)
  obtain ⟨k,r⟩ := d.stable
  let j := k+k+1
  obtain ⟨x,z,m,p⟩ := (h.2 _).mp ((one_iff _).mpr (.inr ⟨j,rfl⟩))
  obtain ⟨y,_,t,a⟩ := h.1.1 _ m
  rw [← (p.injective a).1] at t
  obtain ⟨i,rfl⟩ := (zero_iff _).mp t
  have b : Graph.Entry V f (N i) (H j) := ⟨_,m,p⟩
  have e := entry_iff.mp b; rw [dec_N,dec_H] at e
  let s : Env := fun _ c => if c then j else i
  let u : Env := fun _ c => if c then j+1 else i
  have w : Apart k true s u := by
    refine ⟨k,le_rfl,?_⟩; intro l c; cases c <;> simp [s,u,j]
  have q : Graph.Entry V f (N i) (H (j+1)) := by
    rw [entry_iff,dec_N,dec_H]; exact (r true _ _ w).mp e
  obtain ⟨_,_,g⟩ := h.1.2 _ (N_mem i)
  exact Nat.ne_of_lt (Nat.lt_succ_self j) (H_inj ((g _ b).trans (g _ q).symm))

open R3Logic

theorem triple_iff {f x y z : U} : op V f x y z ↔
    ZFSet.pair (ZFSet.pair (dec x) (dec y)) (dec z) ∈ dec f := by
  constructor
  · rintro ⟨p,m,t,a,b⟩; rw [← pair_iff.mp a,← pair_iff.mp b]; exact m
  intro m; obtain ⟨p,e⟩ := down m
  let t := code ((decode x).pair (decode y))
  have a : Graph.Pair V t x y := pair_iff.mpr (dec_code _)
  exact ⟨p,show dec p ∈ dec f by rwa [e],t,a,pair_iff.mpr (by rw [e,pair_iff.mp a])⟩

theorem addition {A B : U} (t : table V 0 A) (e : equations V 0 A B (N 0)) (i j : ℕ) :
    op V A (N i) (N j) (N (i+j)) := by
  induction j with
  | zero => exact (e _ (N_mem i)).1
  | succ j ih =>
    obtain ⟨u,m,p,_⟩ := t.2 _ (N_mem i) _ (N_mem (j+1))
    have d := ((e _ (N_mem i)).2.2 _ (N_mem j) _ (N_mem _) (next j) _ (N_mem (i+j)) _ m).1 ih p
    have eq := ext (x := u) (y := N (i+j+1)) (fun x => (d x).trans (next _ x).symm)
    rwa [eq] at p

theorem no_root (Q : Declared.Order) (z : U) : ¬R4Logic.root V Q z := by
  rintro ⟨w,_,A,_,B,_,_,_,n,t,_,_,u,_,zero,e,_⟩
  obtain rfl := unique_numbers n
  obtain rfl := ext (x := u) (y := N 0) (fun x => iff_of_false (zero x) (empty x))
  have d := (((ObjF.base false (.var 0)).pair (.base false (.var 0))).pair
    (.base false (.var 1))).mem (decode A)
  obtain ⟨k,r⟩ := d.stable
  let i := k+1
  let s : Env := fun l _ => if l = 1 then i+i else i
  let v : Env := fun l _ => if l = 1 then i+i+1 else i
  let u : Env := fun l c => if c then s l c else v l c
  have w : Apart k false s u := by
    refine ⟨i,by unfold i; omega,?_⟩; intro l c; cases c <;> simp [u,s,v,i]; split <;> omega
  have p := addition t e i i
  have q := triple_iff.mp p; rw [dec_N,dec_N] at q
  have a : op V A (N i) (N i) (N (i+i+1)) := by
    rw [triple_iff,dec_N,dec_N]; exact (r false _ _ w).mp q
  obtain ⟨_,_,_,f⟩ := t.2 _ (N_mem i) _ (N_mem i)
  exact Nat.ne_of_lt (Nat.lt_succ_self (i+i)) (N_inj ((f _ (N_mem _) p).symm.trans (f _ (N_mem _) a)))

end R5KFairEnlarge
