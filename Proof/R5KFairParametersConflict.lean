import R5KFairParametersPaid

/-! A test obstruction for arbitrary relations whose distinguished sets
really are the standard finite ordinals and their one-point extension. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairParameters.Conflict
open R5KFairCompile Function R5KLogic R5KLowerGap
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
variable {U : Type} {V : Relation U} {i j t : ℕ} {σ : ℕ → U}

abbrev TrueAt (V : Relation U) (σ : ℕ → U) (p : Formula) :=
  p.Real V (fun _ => True) σ (fun _ _ => False)

theorem duo_read (a : i ≠ 4) (b : j ≠ 4) (c : t ≠ 4) :
    TrueAt V σ (duo i j t) ↔ Graph.Double V (σ j) (σ i) (σ t) := by
  simp only [TrueAt,duo,every_real b.symm,bel,Formula.real_imp,Formula.Real,
    update_self,update_of_ne a,update_of_ne c,Graph.Double,Mem]
  constructor
  · rintro ⟨⟨l,r⟩,h⟩ x
    refine ⟨fun m => or_iff_not_imp_left.mpr (h x m),?_⟩
    rintro (rfl|rfl) <;> assumption
  exact fun h => ⟨⟨(h _).mpr (.inl rfl),(h _).mpr (.inr rfl)⟩,fun x m e => ((h x).mp m).resolve_left e⟩

def ordered (z x y : ℕ) := bounded 5 z (bounded 6 z
  ((duo x 5 x).and ((duo x 6 y).and (duo 5 z 6))))

theorem ordered_mat (h : j ≠ 4) (l : j ≠ 5) (r : j ≠ 6) : Matrix true (ordered j i t) :=
  .bd _ _ l.symm (.bd _ _ r.symm (.both (duo_mat (by decide)) (.both (duo_mat (by decide)) (duo_mat h))))

def GoodSlot (i : ℕ) := i ≤ 3 ∨ 7 ≤ i

theorem ordered_read (a : GoodSlot i) (b : GoodSlot j) (c : GoodSlot t) :
    TrueAt V σ (ordered j i t) ↔ Graph.Pair V (σ j) (σ i) (σ t) := by
  unfold GoodSlot at *
  unfold TrueAt at *
  have d := @duo_read U V
  unfold TrueAt at d
  simp (disch := omega) only [ordered,bounded,bel,Formula.Real,update_self,update_of_ne,d,Graph.Pair]
  constructor
  · rintro ⟨s,_,u,_,h⟩; exact ⟨s,u,h⟩
  rintro ⟨s,u,r,l,h⟩; exact ⟨s,(h _).mpr (.inl rfl),u,(h _).mpr (.inr rfl),r,l,h⟩

def ask (x z w : ℕ) := Graph.either
  ((every 7 x (.neg (.eq 7 7))).and (ordered z x w))
  (bounded 8 x ((every 7 x (Graph.either (bel 7 8) (.eq 7 8))).and (ordered z x 8)))

def request := ask 0 1 2
def trim := bounded 9 10 (ask 9 0 10)

theorem ask_mat (a : i ≠ 7) (b : i ≠ 8) (c : j ≤ 1) : Matrix true (ask i j t) := by
  have o (k) : Matrix true (ordered j i k) := ordered_mat (by omega) (by omega) (by omega)
  refine .neg (.both (.neg (.both (every_small a.symm (.neg (.eq _ _))) (o t)))
    (.neg (.bd _ _ b.symm (.both (every_small a.symm ?_) (o 8)))))
  exact .neg (.both (.neg (.mem _ _)) (.neg (.eq _ _)))

theorem small : Matrix true request := ask_mat (by decide) (by decide) (by decide)

theorem fresh : ¬request.free false 3 := by
  simp [request,ask,ordered,duo,Graph.either,every,bounded,bel,Formula.imp,Formula.free]

theorem source : Source.Base (Schema.collect request) := .collect small fresh

theorem cut_small : Matrix true trim := .bd _ _ (by decide) (ask_mat (by decide) (by decide) (by decide))

theorem cut_fresh : ¬trim.free false 2 := by
  simp [trim,ask,ordered,duo,Graph.either,every,bounded,bel,Formula.imp,Formula.free]

theorem cut_source : Source.Base (.ex 2 (Source.sep trim)) := .separate cut_small cut_fresh

def RowOf (V : Relation U) (w x z : U) :=
  (Index.Zero V x ∧ Graph.Pair V z x w) ∨
  ∃ r, Mem V r x ∧ (∀ s, Mem V s x → Mem V s r ∨ s = r) ∧ Graph.Pair V z x r

theorem read_ask (a : i = 0 ∨ i = 9) (b : j ≤ 1) (c : t = 2 ∨ t = 10) :
    TrueAt V σ (ask i j t) ↔ RowOf V (σ t) (σ i) (σ j) := by
  have d := @ordered_read U V
  unfold GoodSlot TrueAt at d
  simp (disch := omega) only [TrueAt,ask,Graph.either_real,every_real,bounded,bel,Formula.Real,
    update_self,update_of_ne,d,RowOf,Index.Zero,Mem,not_true_eq_false]

structure Standard (V : Relation U) (w c : U) (N : ℕ → U) : Prop where
  inj : Injective N
  mem : ∀ x n, Mem V x (N n) ↔ ∃ m < n, N m = x
  base : ∀ x, Mem V x w ↔ ∃ i, N i = x
  top : ∀ x, Mem V x c ↔ x = w ∨ ∃ i, N i = x

variable {w c : U} {N : ℕ → U}

def value (w : U) (N : ℕ → U) : ℕ → U
  | 0 => w
  | i+1 => N i

theorem Standard.iff (s : Standard V w c N) (i : ℕ) (z : U) :
    RowOf V w (N i) z ↔ Graph.Pair V z (N i) (value w N i) := by
  cases i with
  | zero =>
    have h : Index.Zero V (N 0) := by
      intro x m; obtain ⟨_,l,_⟩ := (s.mem _ _).mp m; omega
    exact ⟨fun r => (r.resolve_right fun ⟨_,m,_⟩ => h _ m).2,fun p => .inl ⟨h,p⟩⟩
  | succ i =>
    have a := (s.mem _ (i+1)).mpr ⟨i,Nat.lt_succ_self i,rfl⟩
    constructor
    · rintro (⟨h,_⟩|⟨r,m,d,e⟩)
      · exact (h _ a).elim
      obtain ⟨j,l,rfl⟩ := (s.mem _ _).mp m
      rcases d _ a with h|h
      · obtain ⟨k,r,u⟩ := (s.mem _ _).mp h; have := s.inj u; omega
      rw [value,h]; exact e
    intro h
    refine .inr ⟨_,a,?_,h⟩
    intro x m
    obtain ⟨j,l,rfl⟩ := (s.mem _ _).mp m
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with j|rfl
    · exact .inl ((s.mem _ _).mpr ⟨_,j,rfl⟩)
    exact .inr rfl

def Gathers (V : Relation U) (w b : U) :=
  ∀ x, Mem V x w → ∃ z, Mem V z b ∧ RowOf V w x z

def Cuts (V : Relation U) (w b f : U) :=
  ∀ z, Mem V z f ↔ Mem V z b ∧ ∃ x, Mem V x w ∧ RowOf V w x z

theorem forces_test {b f : U} (s : Standard V w c N) (g : Gathers V w b) (cut : Cuts V w b f) :
    Graph.Surj V f w c := by
  have row (z) (m : Mem V z f) : ∃ i, Graph.Pair V z (N i) (value w N i) := by
    obtain ⟨x,h,d⟩ := ((cut _).mp m).2
    obtain ⟨i,rfl⟩ := (s.base _).mp h
    exact ⟨_,(s.iff _ _).mp d⟩
  have entry (i : ℕ) : Graph.Entry V f (N i) (value w N i) := by
    have m := (s.base _).mpr ⟨i,rfl⟩
    obtain ⟨z,h,d⟩ := g _ m
    exact ⟨z,(cut _).mpr ⟨h,_,m,d⟩,(s.iff _ _).mp d⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro z m
    obtain ⟨i,e⟩ := row z m
    exact ⟨_,_,(s.base _).mpr ⟨i,rfl⟩,e⟩
  · intro x h
    obtain ⟨i,rfl⟩ := (s.base _).mp h
    refine ⟨_,entry i,?_⟩
    rintro y ⟨z,m,p⟩
    obtain ⟨j,e⟩ := row z m
    obtain ⟨d,rfl⟩ := p.injective e
    rw [s.inj d]
  intro y; rw [s.top]; constructor
  · rintro (rfl|⟨i,rfl⟩)
    · exact ⟨_,entry 0⟩
    exact ⟨_,entry (i+1)⟩
  rintro ⟨x,z,m,p⟩
  obtain ⟨i,e⟩ := row z m
  rw [(p.injective e).2]
  cases i with
  | zero => exact .inl rfl
  | succ i => exact .inr ⟨i,rfl⟩

theorem request_read (x z : U) :
    TrueAt V (update (update σ 0 x) 1 z) request ↔ RowOf V (σ 2) x z := by
  rw [request,read_ask (by decide) (by decide) (by decide)]
  simp

theorem trim_read (z : U) : TrueAt V (update σ 0 z) trim ↔ ∃ x, Mem V x (σ 10) ∧ RowOf V (σ 10) x z := by
  have g := @read_ask U V 9 0 10
  unfold TrueAt at g
  simp (disch := decide) only [TrueAt,trim,bounded,Formula.Real,bel,g,Mem,update_self,update_of_ne]

theorem source_forces_test (s : Standard V w c N)
    (pair : ∀ σ, TrueAt V σ (.ex 2 Small.pairing.form))
    (collect : TrueAt V (fun _ => w) (Schema.collect request))
    (sep : ∀ b, TrueAt V (update (fun _ => w) 1 b) (.ex 2 (Source.sep trim))) :
    ∃ f, TrueAt V (update (seed w c) 2 f) Small.surjection.form := by
  have make (x y : U) : ∃ z, Graph.Double V z x y := by
    simpa [TrueAt,Formula.Real,Small.spec] using pair (update (fun _ => x) 1 y)
  have point (x) (m : Mem V x w) : ∃ z, RowOf V w x z := by
    obtain ⟨i,rfl⟩ := (s.base _).mp m
    obtain ⟨a,u⟩ := make (N i) (N i)
    obtain ⟨d,v⟩ := make (N i) (value w N i)
    obtain ⟨z,h⟩ := make a d
    exact ⟨_,(s.iff i z).mpr ⟨_,_,u,v,h⟩⟩
  have g := (Schema.collect_real small fresh).mp collect
  have e := @request_read U V (fun _ => w)
  unfold TrueAt at e
  obtain ⟨b,r⟩ := g (fun x m => (point x m).imp fun z h => (e x z).mpr h)
  have gather : Gathers V w b := by
    intro x m
    obtain ⟨z,j,d⟩ := r x m
    exact ⟨_,j,(e x z).mp d⟩
  have j := (Source.sep_real cut_fresh).mp (sep b)
  rw [real_select cut_fresh] at j
  obtain ⟨f,h⟩ := j
  have cut : Cuts V w b f := by
    have t := @trim_read U V (update (fun _ => w) 1 b)
    unfold TrueAt at t
    simpa only [Cuts,t,update_self,update_of_ne (show (10:ℕ) ≠ 1 by decide)] using h
  exact ⟨f,by simpa [TrueAt,Small.spec,seed] using forces_test s gather cut⟩

end R5KFairParameters.Conflict
