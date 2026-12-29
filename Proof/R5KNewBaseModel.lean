import R5KNewBaseHull
set_option autoImplicit false
noncomputable section
namespace R5KNewBase
open Function R5KFairCompile R5KLogic R5KLowerGap
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KFairOrdinal (Z raw img img_mem)

def V : Relation ℕ := fun _ x y => dec x ∈ dec y
abbrev Real (σ : ℕ → ℕ) (p : Formula) := p.Real V (fun _ => True) σ (fun _ _ => False)

variable {x y z : ℕ} {p : Formula}
theorem wf : WellFounded (Mem V) := ZFSet.mem_wf.onFun (f := dec)

theorem ext (h : ∀ t, Mem V t x ↔ Mem V t y) : x = y := by
  apply inj; by_contra d
  have n : ∃ t, ¬(t ∈ dec x ↔ t ∈ dec y) := by
    by_contra! m; exact d (ZFSet.ext m)
  obtain ⟨a,e⟩ := term x; obtain ⟨b,r⟩ := term y
  have m := h (code (.distinguish a b))
  simp only [Mem,V,dec_code] at m
  rw [← e,← r] at n m
  exact Classical.epsilon_spec n m

theorem two (x y : ℕ) : ∃ z, dec z = {dec x,dec y} := by
  obtain ⟨a,e⟩ := term x; obtain ⟨b,r⟩ := term y
  exact ⟨code (.pair a b),by rw [dec_code,← e,← r]; rfl⟩

theorem double_iff : Graph.Double V z x y ↔ dec z = {dec x,dec y} := by
  have read {u} (h : dec u = {dec x,dec y}) : Graph.Double V u x y := by
    intro t; simp only [Mem,V,h,ZFSet.mem_pair,inj.eq_iff]
  refine ⟨fun h => ?_,read⟩
  obtain ⟨u,e⟩ := two x y
  rw [ext (fun t => (h t).trans (read e t).symm),e]

theorem pair (x y : ℕ) : ∃ z, Graph.Double V z x y := by
  obtain ⟨z,e⟩ := two x y; exact ⟨z,double_iff.mpr e⟩
theorem pair_iff : Graph.Pair V z x y ↔ dec z = ZFSet.pair (dec x) (dec y) := by
  have a : ({dec x,dec x} : Z) = {dec x} := by ext; simp
  constructor
  · rintro ⟨s,d,j,k,h⟩; rw [double_iff.mp h,double_iff.mp j,double_iff.mp k,a,ZFSet.pair]
  intro h
  obtain ⟨s,j⟩ := pair x x; obtain ⟨d,k⟩ := pair x y
  exact ⟨s,d,j,k,double_iff.mpr (by rw [double_iff.mp j,double_iff.mp k,a,h,ZFSet.pair])⟩

theorem entry_iff : Graph.Entry V z x y ↔ ZFSet.pair (dec x) (dec y) ∈ dec z := by
  constructor
  · rintro ⟨s,m,j⟩; rw [← pair_iff.mp j]; exact m
  intro h
  obtain ⟨s,j⟩ := pair x x; obtain ⟨d,k⟩ := pair x y; obtain ⟨u,b⟩ := pair s d
  have q : Graph.Pair V u x y := ⟨s,d,j,k,b⟩
  rw [← pair_iff.mp q] at h
  exact ⟨u,h,q⟩

theorem union_set (x : ℕ) : ∃ z, ∀ y, Mem V y z ↔ ∃ t, Mem V t x ∧ Mem V y t := by
  obtain ⟨a,e⟩ := term x
  refine ⟨code (.join a),fun y => ?_⟩
  rw [Mem,V,dec_code,show val (.join a) = ZFSet.sUnion (dec x) by rw [← e]; rfl,ZFSet.mem_sUnion]
  refine ⟨?_,fun ⟨t,m,j⟩ => ⟨dec t,m,j⟩⟩
  intro h; obtain ⟨b,r⟩ := term y
  refine ⟨code (.middle a b),?_⟩
  simp only [Mem,V,dec_code,← e,← r] at h ⊢
  exact Classical.epsilon_spec h

def num (i : ℕ) := code (.number i)
@[simp] theorem dec_num (i : ℕ) : dec (num i) = natZ i := dec_code _

theorem same_zero : R5KFairOrdinal.N 0 = num 0 := inj (digit_zero.trans (dec_num 0).symm)
theorem same_one : R5KFairOrdinal.N 1 = num 1 := inj (digit_one.trans (dec_num 1).symm)

theorem zero_iff (x : ℕ) : Mem V x 0 ↔ ∃ i, num i = x := by
  rw [Mem,V,dec_zero,small,Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨a,m,e⟩; obtain ⟨i,rfl⟩ := Ordinal.lt_omega0.mp m
    exact ⟨i,inj (by rw [dec_num]; exact e)⟩
  rintro ⟨i,rfl⟩; exact ⟨_,Ordinal.natCast_lt_omega0 i,(dec_num _).symm⟩

theorem n_iff (x i : ℕ) : Mem V x (num i) ↔ ∃ j < i, num j = x := by
  rw [Mem,V,dec_num,natZ,Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨a,m,e⟩; obtain ⟨j,rfl⟩ := Ordinal.lt_omega0.mp (m.trans (Ordinal.natCast_lt_omega0 i))
    exact ⟨j,Nat.cast_lt.mp m,inj (by rw [dec_num]; exact e)⟩
  rintro ⟨j,l,rfl⟩; exact ⟨_,Nat.cast_lt.mpr l,(dec_num _).symm⟩
theorem empty : Index.Zero V (num 0) := by
  intro x m; obtain ⟨_,l,_⟩ := (n_iff _ _).mp m; omega

theorem next (i : ℕ) : Check.Succ V (num i) (num (i+1)) := by
  intro x; rw [n_iff,n_iff,Nat.exists_lt_succ_right,eq_comm (a := x)]

theorem num_mem (i : ℕ) : Mem V (num i) 0 := (zero_iff _).mpr ⟨_,rfl⟩

theorem numbers : NumberSet V 0 := by
  refine ⟨⟨_,num_mem 0,empty⟩,?_,?_⟩
  · intro x m; obtain ⟨i,rfl⟩ := (zero_iff _).mp m; exact ⟨_,num_mem _,next i⟩
  intro x m; obtain ⟨i,rfl⟩ := (zero_iff _).mp m
  cases i with
  | zero => exact .inl empty
  | succ => exact .inr ⟨_,num_mem _,next _⟩


theorem trans_of_ord {a : Ordinal.{0}} (h : dec x = a.toZFSet) : Head.Trans V x := by
  intro y m z b; change dec y ∈ dec x at m; change dec z ∈ dec y at b
  change dec z ∈ dec x; rw [h] at m ⊢
  obtain ⟨r,l,e⟩ := Ordinal.mem_toZFSet_iff.mp m; rw [← e] at b
  obtain ⟨s,j,v⟩ := Ordinal.mem_toZFSet_iff.mp b
  exact Ordinal.mem_toZFSet_iff.mpr ⟨s,j.trans l,v⟩

theorem good : NumberSet V 0 ∧ Head.Ord V 1 ∧ ¬Index.Zero V 1 := by
  refine ⟨numbers,⟨trans_of_ord (a := Ordinal.omega 1) dec_one,?_⟩,fun h => h 0 ?_⟩
  · intro x h; rw [Mem,V,dec_one,large,Ordinal.mem_toZFSet_iff] at h
    obtain ⟨a,_,e⟩ := h; exact trans_of_ord e.symm
  rw [Mem,V,dec_zero,dec_one]; exact small_lt

theorem no_test (f : ℕ) : ¬Graph.Surj V f 0 1 := by
  intro h
  obtain ⟨a,e⟩ := term f
  let u := code (.avoid a)
  have eu : dec u = miss (dec f) := by rw [← e]; exact dec_code _
  have r := Classical.choose_spec (omitted (pick (dec f)))
  obtain ⟨x,z,m,p⟩ := (h.2 u).mp (by rw [Mem,V,eu,dec_one]; exact r.1)
  obtain ⟨y,_,t,d⟩ := h.1.1 _ m
  rw [← (p.injective d).1] at t
  obtain ⟨i,rfl⟩ := (zero_iff _).mp t
  let v := code (.atNat a i)
  have ev : dec v = pick (dec f) i := by rw [← e]; exact dec_code _
  have j : Graph.Entry V f (num i) u := ⟨z,m,p⟩
  have b : Graph.Entry V f (num i) v := by
    apply entry_iff.mpr; rw [ev,dec_num]
    have q := entry_iff.mp j; rw [dec_num] at q
    exact Classical.epsilon_spec (show ∃ w, ZFSet.pair (natZ i) w ∈ dec f from ⟨_,q⟩)
  obtain ⟨_,_,s⟩ := h.1.2 _ (num_mem i)
  exact r.2 i (ev.symm.trans ((congrArg dec ((s _ b).trans (s _ j).symm)).trans eu))
end R5KNewBase
