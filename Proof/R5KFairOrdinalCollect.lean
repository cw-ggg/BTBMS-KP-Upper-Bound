import R5KFairOrdinalMove
set_option autoImplicit false
noncomputable section
namespace R5KFairOrdinal
open Function R5KFairCompile R5KLogic R5KLowerGap
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KFairRegular (Columns)
open R5KFairFamilies (Ready)
open R5KLowerRestart.FairRun (X)

open R5KFairParameters.Conflict (request request_read RowOf)
open R5KFairRegular (matrix collect_mat)
variable {f : Stream} {b : Bool} {s : Set Z} {p q : Formula} {σ : ℕ → U}

theorem Line.pattern (h : Line b f) {i : ℕ} (e : Fine (f i)) :
    ∃ p k, ∀ c : Code, (∀ j < k, (read c).2 j = dec j) → draw b (read c).2 p = f := by
  induction h with
  | const x =>
    refine ⟨.param (code e),code e+1,fun c t => funext fun _ => ?_⟩
    exact (t _ (Nat.lt_succ_self _)).trans (dec_code e)
  | base k => exact ⟨.base k,0,fun _ _ => rfl⟩
  | duo _ _ h k =>
    obtain ⟨p,n,u⟩ := h (e.down (ZFSet.mem_pair.mpr (.inl rfl)))
    obtain ⟨q,m,v⟩ := k (e.down (ZFSet.mem_pair.mpr (.inr rfl)))
    refine ⟨.duo p q,max n m,fun c t => ?_⟩
    rw [draw,u c (fun _ l => t _ (by omega)),v c (fun _ l => t _ (by omega))]

theorem combine (x y : U) : ∃ z, ∀ t, Mem V t z ↔ Mem V t x ∨ Mem V t y := by
  obtain ⟨p,a⟩ := pair x y; obtain ⟨z,j⟩ := union_set p
  refine ⟨z,fun t => (j t).trans ?_⟩
  constructor
  · rintro ⟨u,m,h⟩; rcases (a _).mp m with rfl|rfl; exact .inl h; exact .inr h
  rintro (m|m)
  · exact ⟨_,(a _).mpr (.inl rfl),m⟩
  exact ⟨_,(a _).mpr (.inr rfl),m⟩

theorem Slim.cover (h : Slim s) : ∃ z : U, ∀ t, dec t ∈ s → Mem V t z := by
  induction h with
  | sub _ e ih => obtain ⟨z,h⟩ := ih; exact ⟨z,fun _ m => h _ (e m)⟩
  | join _ _ j k =>
    obtain ⟨x,h⟩ := j; obtain ⟨y,r⟩ := k; obtain ⟨z,v⟩ := combine x y
    exact ⟨z,fun t m => (v t).mpr (m.imp (h t) (r t))⟩
  | @lane b f h =>
    by_cases e : ∃ i, Fine (f i)
    · obtain ⟨i,t⟩ := e
      obtain ⟨p,k,r⟩ := h.pattern t
      obtain ⟨c,j⟩ := env dec (fun i => (decode i).known) k
      refine ⟨code (all_fine (.series b p c)),fun t m => ?_⟩
      rw [Mem,V,dec_code,show val (.series b p c) = ZFSet.range f by rw [← r c j]; rfl]
      exact ZFSet.mem_range.mpr m
    exact ⟨0,fun t ⟨i,j⟩ => (e ⟨i,j.symm ▸ decode t⟩).elim⟩

theorem cover_iff (a : Set U) : (∃ z, ∀ t ∈ a, Mem V t z) ↔ Slim (dec '' a) := by
  constructor
  · rintro ⟨z,h⟩; apply (decode z).thin.sub; rintro _ ⟨t,m,rfl⟩; exact h t m
  intro h; obtain ⟨z,r⟩ := h.cover; exact ⟨z,fun _ m => r _ (Set.mem_image_of_mem _ m)⟩

def Hits (σ : ℕ → U) (p : Formula) (x y : U) := Real (update (update σ 0 x) 1 y) p

def Chosen (σ : ℕ → U) (p : Formula) (g : U → U) := ∀ x, Mem V x (σ 2) → Hits σ p x (g x)

def Output (σ : ℕ → U) (g : U → U) := (dec ∘ g) '' {x | Mem V x (σ 2)}

theorem choose_iff : (∃ z, ∀ x, Mem V x (σ 2) → ∃ y, Mem V y z ∧ Hits σ p x y) ↔
    ∃ g, Chosen σ p g ∧ Slim (Output σ g) := by
  constructor
  · rintro ⟨z,h⟩
    choose! g t using h
    refine ⟨g,fun x m => (t x m).2,(decode z).thin.sub ?_⟩
    rintro _ ⟨x,m,rfl⟩; exact (t x m).1
  rintro ⟨g,t,h⟩; obtain ⟨z,r⟩ := h.cover
  exact ⟨z,fun x m => ⟨g x,r _ ⟨x,m,rfl⟩,t _ m⟩⟩

def Gap (σ : ℕ → U) (p : Formula) := (∀ x, Mem V x (σ 2) → ∃ y, Hits σ p x y) ∧
  ∀ z : U, ∃ x, Mem V x (σ 2) ∧ ∀ y, Mem V y z → ¬Hits σ p x y

theorem gap_iff (m : Matrix true q) (f : ¬q.free false 3) :
    ¬Real σ (Schema.collect q) ↔ Gap σ q := by
  rw [Real,Schema.collect_real m f,Collected,Classical.not_imp]
  push Not; rfl

theorem gap_characterization : Gap σ p ↔ (∃ g, Chosen σ p g) ∧
    ∀ g, Chosen σ p g → ¬Slim (Output σ g) := by
  have e : (∀ x, Mem V x (σ 2) → ∃ y, Hits σ p x y) ↔ ∃ g, Chosen σ p g := by
    constructor
    · intro h; choose! g t using h; exact ⟨_,t⟩
    rintro ⟨g,t⟩; exact fun x m => ⟨_,t _ m⟩
  have k := not_congr (choose_iff (σ := σ) (p := p))
  push Not at k; exact and_congr e k

def Family (σ : ℕ → U) (p : Formula) := {z : Z | ∃ x y, Mem V x (σ 2) ∧ Hits σ p x y ∧ dec y = z}

theorem Gap.wide (h : Gap σ p) : ¬Slim (Family σ p) := by
  intro m; obtain ⟨z,t⟩ := m.cover; obtain ⟨x,a,r⟩ := h.2 z; obtain ⟨y,b⟩ := h.1 x a
  exact r y (t y ⟨x,y,a,b,rfl⟩) b

theorem capture (w : U) : ∃ z, dec z = img (stepPair (dec w)) (dec w) := by
  obtain ⟨x,e⟩ := (decode w).known
  exact ⟨code (all_fine (.pred x)),by rw [dec_code,← e]; rfl⟩

theorem row_exact {w x y : U} (h : RowOf V w x y) : dec y = stepPair (dec w) (dec x) := by
  unfold stepPair
  rcases h with ⟨z,p⟩|⟨r,m,t,p⟩
  · have e : ¬∃ s, Last (dec x) s := by
      rintro ⟨s,j,_⟩; obtain ⟨a,rfl⟩ := down j; exact z _ j
    rw [prev,dif_neg e]; exact pair_iff.mp p
  have j : Last (dec x) (dec r) := by
    refine ⟨m,fun s a => ?_⟩; obtain ⟨u,rfl⟩ := down a
    exact (t u a).imp id (congrArg dec)
  rw [prev_eq _ j]; exact pair_iff.mp p

theorem request_slim (σ : ℕ → U) : Slim (Family σ request) := by
  apply ((decode (σ 2)).thin.steps (dec (σ 2))).sub
  rintro _ ⟨x,y,m,a,rfl⟩
  exact ⟨_,m,(row_exact ((request_read (σ := σ) _ _).mp a)).symm⟩

theorem request_ok (σ : ℕ → U) : Real σ (Schema.collect request) := by
  by_contra h
  exact ((gap_iff R5KFairParameters.Conflict.small R5KFairParameters.Conflict.fresh).mp h).wide (request_slim σ)

theorem closed_pair {x y z : Obj} (p : Graph.Pair ambient z x y) : z.2 = [] := by
  obtain ⟨s,_,_,_,h⟩ := p
  exact (readback.mp ((h s).mpr (.inl rfl))).2.1

theorem closed_row {x y w : Obj} (h : RowOf ambient w x y) : y.2 = [] := by
  rcases h with ⟨_,p⟩|⟨_,_,_,p⟩ <;> exact closed_pair p

theorem row_back {w x y : Obj} (m : Mem ambient x w) (h : RowOf ambient w x y) :
    RowOf V w.1 x.1 y.1 := by
  have s := small_same R5KFairParameters.Conflict.small
    (update (update (fun _ => w.1) 0 x.1) 1 y.1)
  simp only [Actual,Real,TrueAt,out,comp_update] at s
  apply (request_read (σ := fun _ => w.1) _ _).mp
  apply s.mp
  apply (request_read (V := ambient) _ _).mpr
  simp only [comp_apply,atom_fst (readback.mp m).1,atom_fst (readback.mp m).2.1,atom_fst (closed_row h)]
  exact h

theorem request_actual (τ : ℕ → Obj) : TrueAt τ (Schema.collect request) := by
  rw [TrueAt,Schema.collect_real R5KFairParameters.Conflict.small R5KFairParameters.Conflict.fresh]
  intro h
  obtain ⟨z,e⟩ := capture (τ 2).1
  refine ⟨atom z,fun x m => ?_⟩
  obtain ⟨y,t⟩ := h _ m
  have a := (request_read (σ := τ) (V := ambient) x y).mp t
  refine ⟨y,readback.mpr ⟨closed_row a,rfl,?_⟩,t⟩
  change dec y.1 ∈ dec z
  rw [e,img_mem]
  exact ⟨_,(readback.mp m).2.2,(row_exact (row_back m a)).symm⟩

end R5KFairOrdinal
