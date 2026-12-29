import R5KFairMobileSepRow
set_option autoImplicit false
noncomputable section
namespace R5KFairMobileSep
open Function R5KFairCompile R5KLogic R5KLowerGap
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded

variable {A : Type} {E : Relation A}
open R5KFairOrdinal

def Y (i : ℕ) := if i % 2 = 0 then R5KFairOrdinal.N (i/2) else R5KFairOrdinal.H (i/2)

theorem covers (x : ℕ) : Mem V x 1 ↔ ∃ i, Y i = x := by
  rw [one_iff,zero_iff]; constructor
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨2*i,by simp [Y]⟩
    exact ⟨2*i+1,by simp (disch := omega) [Y,show (2*i+1)/2=i by omega]⟩
  rintro ⟨n,rfl⟩; unfold Y; split
  · exact .inl ⟨_,rfl⟩
  exact .inr ⟨_,rfl⟩

theorem plus_two (i : ℕ) : Check.Succ V (Y i) (Y (i+2)) := by
  unfold Y
  rw [show (i+2) % 2 = i % 2 by omega, show (i+2)/2 = i/2+1 by omega]
  split
  · exact R5KFairOrdinal.next _
  intro x; rw [high_iff,high_iff,Nat.exists_lt_succ_right,or_assoc,eq_comm (a := x)]

abbrev num := R5KFairOrdinal.N

theorem pair_at (i) : ∃ p, Graph.Pair V p (num i) (Y i) :=
  ⟨_,R5KFairOrdinal.pair_iff.mpr (dec_code ((R5KFairOrdinal.decode _).pair (R5KFairOrdinal.decode _)))⟩

theorem finite_graph (n : ℕ) : ∃ f, ∀ p, Mem V p f ↔ ∃ i ≤ n, Graph.Pair V p (num i) (Y i) := by
  induction n with
  | zero =>
    obtain ⟨p,b⟩ := pair_at 0
    obtain ⟨z,h⟩ := pair p p
    refine ⟨z,fun x => ?_⟩
    rw [h,or_self]
    constructor
    · rintro rfl; exact ⟨0,le_rfl,b⟩
    rintro ⟨i,l,d⟩; obtain rfl := Nat.eq_zero_of_le_zero l
    exact inj ((R5KFairOrdinal.pair_iff.mp d).trans (R5KFairOrdinal.pair_iff.mp b).symm)
  | succ n ih =>
    obtain ⟨f,r⟩ := ih
    obtain ⟨p,b⟩ := pair_at (n+1)
    obtain ⟨z,h⟩ := pair p p
    obtain ⟨a,j⟩ := combine f z
    refine ⟨a,fun x => ?_⟩
    have u : Mem V x z ↔ Graph.Pair V x (num (n+1)) (Y (n+1)) := by
      rw [h,or_self,R5KFairOrdinal.pair_iff,← R5KFairOrdinal.pair_iff.mp b,inj.eq_iff]
    rw [j,r,u]
    constructor
    · rintro (⟨i,l,t⟩|t); exact ⟨i,by omega,t⟩; exact ⟨_,le_rfl,t⟩
    rintro ⟨i,l,t⟩; rcases Nat.lt_or_eq_of_le l with e|rfl
    · exact .inl ⟨_,by omega,t⟩
    exact .inr t

structure Copy (E : Relation A) (a : A) (e : ℕ → A) : Prop where
  ext : ∀ x y, (∀ r, Mem E r x ↔ Mem E r y) → x = y
  inj : Injective e
  mem : ∀ x y, Mem E (e x) (e y) ↔ Mem V x y
  down : ∀ x y, Mem E x (e y) → ∃ i, e i = x
  full : ∀ i, Mem E (e i) a

namespace Copy
variable {e : ℕ → A} {a : A} (s : Copy E a e)
include s

theorem succ {x y} (h : Check.Succ V x y) : Check.Succ E (e x) (e y) := by
  intro t
  constructor
  · intro m; obtain ⟨i,rfl⟩ := s.down _ _ m
    rw [s.mem,s.inj.eq_iff]; exact (h _).mp ((s.mem _ _).mp m)
  rintro (m|rfl)
  · obtain ⟨i,rfl⟩ := s.down _ _ m
    exact (s.mem _ _).mpr ((h _).mpr (.inl ((s.mem _ _).mp m)))
  exact (s.mem _ _).mpr ((h _).mpr (.inr rfl))

theorem double {p x y} (h : Graph.Double V p x y) : Graph.Double E (e p) (e x) (e y) := by
  intro t
  constructor
  · intro m; obtain ⟨i,rfl⟩ := s.down _ _ m
    exact ((h _).mp ((s.mem _ _).mp m)).imp (congrArg e) (congrArg e)
  rintro (rfl|rfl)
  · exact (s.mem _ _).mpr ((h _).mpr (.inl rfl))
  exact (s.mem _ _).mpr ((h _).mpr (.inr rfl))

theorem pair {p x y} (h : Graph.Pair V p x y) : Graph.Pair E (e p) (e x) (e y) := by
  obtain ⟨_,_,u,v,d⟩ := h
  exact ⟨_,_,s.double u,s.double v,s.double d⟩

theorem series : Series E a (e 0) (e 1) (e ∘ num) (e ∘ Y) := by
  refine ⟨s.ext,s.inj.comp N_inj,?_,?_,rfl,?_,fun i => s.succ (R5KFairOrdinal.next i),
    fun i => s.succ (plus_two i),?_,?_⟩
  · intro x; constructor
    · intro m; obtain ⟨i,rfl⟩ := s.down _ _ m
      obtain ⟨j,rfl⟩ := (zero_iff _).mp ((s.mem _ _).mp m); exact ⟨j,rfl⟩
    rintro ⟨i,rfl⟩; exact (s.mem _ _).mpr (N_mem _)
  · intro x; constructor
    · intro m; obtain ⟨i,rfl⟩ := s.down _ _ m
      obtain ⟨j,rfl⟩ := (covers _).mp ((s.mem _ _).mp m); exact ⟨j,rfl⟩
    rintro ⟨i,rfl⟩; exact (s.mem _ _).mpr ((covers _).mpr ⟨i,rfl⟩)
  · apply congrArg e; apply R5KFairOrdinal.inj
    change dec (R5KFairOrdinal.H 0) = dec 0; rw [dec_H,dec_zero]; rfl
  · intro i; obtain ⟨p,b⟩ := pair_at i; exact ⟨_,s.full p,s.pair b⟩
  intro n; obtain ⟨f,h⟩ := finite_graph n
  refine ⟨_,s.full f,fun x y => ⟨?_,?_⟩⟩
  · rintro ⟨p,m,b⟩; obtain ⟨i,rfl⟩ := s.down _ _ m
    obtain ⟨j,l,t⟩ := (h _).mp ((s.mem _ _).mp m)
    exact ⟨j,l,(s.pair t).injective b⟩
  rintro ⟨i,l,rfl,rfl⟩; obtain ⟨p,b⟩ := pair_at i
  exact ⟨_,(s.mem _ _).mpr ((h _).mpr ⟨_,l,b⟩),s.pair b⟩
end Copy
end R5KFairMobileSep
