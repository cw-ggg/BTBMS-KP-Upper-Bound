import R5KFairEnlargeCover
set_option autoImplicit false
noncomputable section
namespace R5KFairEnlarge
open Function R5KFairCompile R5KLogic R5KLowerGap
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KFairFamilies (Ready)
open R5KFairOrdinal (Z img img_mem raw)

/-! The binder places a new value at slot i and leaves every other slot intact. -/
inductive Op where
  | var (i : ℕ)
  | duo (a b : Op)
  | ordered (a b : Op)
  | flatten (a : Op)
  | each (i : ℕ) (a b : Op)
  | filter (i : ℕ) (a : Op) (q : Formula) (mat : Matrix true q)

noncomputable def run : Op → (ℕ → Z) → Z
  | .var i,σ => σ i
  | .duo a b,σ => {run a σ,run b σ}
  | .ordered a b,σ => ZFSet.pair (run a σ) (run b σ)
  | .flatten a,σ => ZFSet.sUnion (run a σ)
  | .each i a b,σ => img (fun z => run b (update σ i z)) (run a σ)
  | .filter i a q _,σ => ZFSet.sep (fun z => raw (update σ i z) q) (run a σ)

def Assign (σ : Env → ℕ → Z) := ∀ i, ObjF (fun s => σ s i)

theorem Assign.put {σ} (h : Assign σ) (i : ℕ) {r} (a : Ren r) {u} (j : ObjF u) :
    Assign (fun s => update (σ (r s)) i (u s)) := by
  intro k; by_cases e : k = i
  · subst k; simp only [update_self]; exact j
  simp only [update_of_ne e]; exact (h _).ren a

theorem Op.closed (t : Op) {σ} (h : Assign σ) : ObjF (fun s => run t (σ s)) := by
  induction t generalizing σ with
  | var i => exact h i
  | duo _ _ ih jh => exact (ih h).two (jh h)
  | ordered _ _ ih jh => exact (ih h).pair (jh h)
  | flatten _ ih => exact (ih h).flatten
  | each i a b ih jh =>
    apply (ih h).image (fun s z => run b (update (σ s) i z))
    exact fun _ e _ j => jh (h.put i e j)
  | filter i a q m ih =>
    apply (ih h).sep (fun s z => raw (update (σ s) i z) q)
    exact fun _ e _ j => definable m _ (h.put i e j)

def eval (t : Op) (σ : ℕ → U) (x : Z) := run t (update (dec ∘ σ) 0 x)

theorem Op.uniform (t : Op) (σ : ℕ → U) : Uniform (eval t σ) := by
  intro f j
  have h : Assign (fun _ => dec ∘ σ) := fun _ => decode _
  exact t.closed (h.put 0 Ren.id j)

theorem Op.fixed_image (t : Op) (σ : ℕ → U) (a : U) :
    ∃ z, ∀ w v g q, Keep w v q g → Avail w (atom z) ∧ Avail v (shift g (atom z)) ∧
      ∀ y, E y (shift g (atom z)) ↔ ∃ x, E (atom x) (shift g (atom a)) ∧
        y = atom y.1 ∧ eval t σ (dec x) = dec y.1 := by
  obtain ⟨z,r⟩ := (t.uniform σ).image a
  refine ⟨z,fun w v g q _ => ⟨by simp [Avail,atom],by simp [Avail,atom,shift],fun y => ?_⟩⟩
  rw [R5KFairCompile.fixed,R5KFairCompile.fixed]
  constructor
  · intro m
    obtain ⟨x,h,j⟩ := (r _).mp (readback.mp m).2.2
    exact ⟨x,(read_atom _ _).mpr h,(atom_fst (readback.mp m).1).symm,j⟩
  rintro ⟨x,h,e,j⟩; rw [e]
  exact (read_atom _ _).mpr ((r _).mpr ⟨_,(read_atom _ _).mp h,j⟩)
variable {τ : ℕ → Obj} {q : Formula}
def Selects (τ : ℕ → Obj) (q : Formula) (g : Obj → U) :=
  ∀ x, E x (τ 2) → TrueAt (update (update τ 0 x) 1 (atom (g x))) q

def Range (τ : ℕ → Obj) (g : Obj → U) := (dec ∘ g) '' {x | E x (τ 2)}

theorem actual_criterion (m : Matrix true q) (fr : ¬q.free false 3) : TrueAt τ (Schema.collect q) ↔
    ((∀ x, E x (τ 2) → ∃ y, TrueAt (update (update τ 0 x) 1 y) q) →
      ∃ g, Selects τ q g ∧ Cover (Range τ g)) := by
  rw [TrueAt,Schema.collect_real m fr]
  constructor
  · intro h j; obtain ⟨z,t⟩ := h j
    choose! g a b using t
    refine ⟨Prod.fst ∘ g,fun x l => ?_,cover_iff.mpr ⟨z.1,?_⟩⟩
    · rw [comp_apply,atom_fst (readback.mp (a x l)).1]; exact b x l
    rintro _ ⟨x,l,rfl⟩; exact (readback.mp (a x l)).2.2
  intro h j; obtain ⟨g,t,r⟩ := h j; obtain ⟨z,s⟩ := r.bound
  exact ⟨atom z,fun x l => ⟨_,(read_atom _ _).mpr (s ⟨x,l,rfl⟩),t x l⟩⟩

variable {w : World} {o : OrderD} {ρ : Valuation} {k i L : ℕ} {Q : Declared.Order}

theorem Op.paid (t : Op) (σ : ℕ → U) (m : Matrix true q) (fr : ¬q.free false 3)
    (e : ∀ x, Mem V x (σ 2) → Hits σ q x (code ((t.uniform σ).atCode x)))
    (z : Core B o ρ Q i L w) (pay : Pay w (bank L (k+1))) (d : size (Schema.collect q) ≤ L)
    (b : size (Schema.collect q) < k) :
    ∃ v f, Step o ρ w v L k f ∧ Core B o ρ Q i L v ∧ Pay v (bank L k) ∧
      Yes B o ρ v (tr (out σ) true (Schema.collect q)) ∧ ¬No B o ρ v (tr (out σ) true (Schema.collect q)) := by
  have h : Solves σ q := ⟨_,t.uniform σ,fun x j => ⟨_,dec_code _,e x j⟩⟩
  simpa only [fixed_out] using R5KFairEnlarge.paid (.collect m fr) (h.actual m fr) (ready _ _) z pay d b

theorem not_slim : ∃ z, ¬R5KFairOrdinal.Slim (dec z).toSet := by
  obtain ⟨z,r⟩ := square 0 0
  refine ⟨z,fun h => ?_⟩
  obtain ⟨k,j⟩ := h.bound
  have a := entry_iff.mp (r _ _ (N_mem (k+1)) (N_mem (2*k+2)))
  rw [dec_N,dec_N] at a
  have := j false false _ _ a; unfold R5KFairOrdinal.Close at this; omega

end R5KFairEnlarge
