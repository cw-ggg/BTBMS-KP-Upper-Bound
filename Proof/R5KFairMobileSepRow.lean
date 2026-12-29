import R5KFairMobileBoundary
set_option autoImplicit false
noncomputable section
namespace R5KFairMobileSep
open Function R5KFairCompile R5KLogic R5KLowerGap
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded

variable {A : Type} {E : Relation A}

def Rule (E : Relation A) (w t z u f x y : A) :=
  (x = z ∧ y = z) ∨ (x = u ∧ y = w) ∨
    someIn E w fun i => someIn E w fun j => someIn E t fun b =>
      Check.Succ E i j ∧ Check.Succ E j x ∧ Graph.Entry E f i b ∧ Check.Succ E b y

def Row (E : Relation A) (a w t z u p : A) :=
  someIn E w fun x => someIn E t fun y => Graph.Pair E p x y ∧
  someIn E a fun f => Graph.Entry E f x y ∧ allIn E w fun i => allIn E t fun b =>
    Graph.Entry E f i b → Rule E w t z u f i b

set_option maxHeartbeats 1200000 in
theorem small : Small 7 (fun _ E σ => Row E (σ 1) (σ 3) (σ 4) (σ 5) (σ 6) (σ 0)) := by
  unfold Row Rule
  repeat' first | apply Small.pair <;> omega | apply Small.entry <;> omega
                | apply Small.succ <;> omega | bound_step

def matrix := bounded 2 1 small.form
abbrev sentence := Formula.ex 2 (Source.sep matrix)
theorem bounded_row : Matrix true matrix := .bd _ _ (by decide) small.mat
theorem fresh : ¬matrix.free false 2 := by simp [matrix,bounded,Formula.free]
theorem source : Source.Base sentence := .separate bounded_row fresh

theorem read (σ : ℕ → A) (h : ∃ y, Mem E y (σ 1)) (x : A) :
    matrix.Real E (fun _ => True) (update σ 0 x) (fun _ _ => False) ↔
      Row E (σ 1) (σ 3) (σ 4) (σ 5) (σ 6) x := by
  simp (disch := decide) only [matrix,bounded,Formula.Real,bel,update_self,update_of_ne,Small.spec]
  exact ⟨fun ⟨_,_,e⟩ => e,fun e => ⟨_,h.choose_spec,e⟩⟩

structure Series (E : Relation A) (a w t : A) (N Y : ℕ → A) : Prop where
  ext : ∀ x y, (∀ r, Mem E r x ↔ Mem E r y) → x = y
  inj : Injective N
  omega : ∀ x, Mem E x w ↔ ∃ i, N i = x
  range_eq : ∀ x, Mem E x t ↔ ∃ i, Y i = x
  zero : Y 0 = N 0
  one : Y 1 = w
  next : ∀ i, Check.Succ E (N i) (N (i+1))
  jump : ∀ i, Check.Succ E (Y i) (Y (i+2))
  row : ∀ i, ∃ p, Mem E p a ∧ Graph.Pair E p (N i) (Y i)
  finite : ∀ n, ∃ f, Mem E f a ∧ ∀ x y, Graph.Entry E f x y ↔ ∃ i ≤ n, N i = x ∧ Y i = y

namespace Series
variable {a w t : A} {N Y : ℕ → A}

theorem correct (s : Series E a w t N Y) (p : A) :
    Row E a w t (N 0) (N 1) p ↔ ∃ i, Graph.Pair E p (N i) (Y i) := by
  have m (i) := (s.omega (N i)).mpr ⟨i,rfl⟩
  have r (i) := (s.range_eq (Y i)).mpr ⟨i,rfl⟩
  constructor
  · rintro ⟨x,h,y,k,b,f,_,e,g⟩
    obtain ⟨n,rfl⟩ := (s.omega _).mp h
    have unique (i : ℕ) (v : A) (l : Mem E v t) (d : Graph.Entry E f (N i) v) : v = Y i := by
      induction i using Nat.strong_induction_on generalizing v with
      | h i ih =>
        rcases g _ (m i) _ l d with ⟨u,j⟩|⟨u,j⟩|⟨x,h,y,k,b,c,j,o,q,z⟩
        · rw [s.inj u,s.zero,j]
        · rw [s.inj u,s.one,j]
        obtain ⟨v',rfl⟩ := (s.omega _).mp h
        have eq : y = N (v'+1) := s.ext _ _ fun x => (j x).trans (s.next v' x).symm
        subst y
        have num := s.inj (s.ext _ _ fun x => (o x).trans (s.next (v'+1) x).symm)
        subst i
        rw [ih v' (by omega) b c q] at z
        exact s.ext _ _ fun x => (z x).trans (s.jump v' x).symm
    exact ⟨n,unique n y k e ▸ b⟩
  rintro ⟨i,b⟩
  obtain ⟨f,h,d⟩ := s.finite i
  refine ⟨_,m i,_,r i,b,f,h,(d _ _).mpr ⟨i,le_rfl,rfl,rfl⟩,?_⟩
  intro x _ y _ q
  obtain ⟨j,l,rfl,rfl⟩ := (d _ _).mp q
  match j with
  | 0 => exact .inl ⟨rfl,s.zero⟩
  | 1 => exact .inr (.inl ⟨rfl,s.one⟩)
  | j+2 => exact .inr (.inr ⟨_,m j,_,m (j+1),_,r j,s.next _,s.next _,
      (d _ _).mpr ⟨j,by omega,rfl,rfl⟩,s.jump _⟩)

theorem forces (s : Series E a w t N Y) {f : A}
    (cut : ∀ p, Mem E p f ↔ Mem E p a ∧ Row E a w t (N 0) (N 1) p) :
    Graph.Surj E f w t := by
  have row (p) (h : Mem E p f) := (s.correct _).mp ((cut p).mp h).2
  have entry (i : ℕ) : Graph.Entry E f (N i) (Y i) := by
    obtain ⟨p,m,b⟩ := s.row i
    exact ⟨_,(cut p).mpr ⟨m,(s.correct p).mpr ⟨i,b⟩⟩,b⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro p h; obtain ⟨i,b⟩ := row _ h
    exact ⟨_,_,(s.omega _).mpr ⟨i,rfl⟩,b⟩
  · intro x m; obtain ⟨i,rfl⟩ := (s.omega x).mp m
    refine ⟨_,entry i,?_⟩
    rintro y ⟨p,k,b⟩; obtain ⟨j,d⟩ := row _ k
    obtain ⟨l,r⟩ := b.injective d
    rw [s.inj l,r]
  intro y; rw [s.range_eq]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,entry i⟩
  rintro ⟨_,p,h,b⟩; obtain ⟨i,d⟩ := row _ h
  exact ⟨i,(b.injective d).2.symm⟩
end Series
end R5KFairMobileSep
