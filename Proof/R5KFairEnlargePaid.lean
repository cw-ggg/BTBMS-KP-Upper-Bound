import R5KFairEnlargeGrid
/-! The same source and payment rules as R5KFairOrdinalPaid, on this carrier. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairEnlarge
open Function R5KFairCompile R5KLogic R5KLowerGap
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KFairRegular (Columns)
open R5KFairFamilies (Ready)
open R5KLowerRestart.FairRun (X)

open R5KFairParameters.Conflict (request request_read RowOf)
open R5KFairRegular (matrix collect_mat)
open R5KFairRegular (some_name)
variable {α : Type} {w : World} {o : OrderD} {ρ : Valuation} {k i L : ℕ} {Q : Declared.Order}
  {q p : Formula} {σ : ℕ → U} {τ : ℕ → Obj} {A : R5KLogic.N α}
theorem both_ex {j : ℕ} (σ : ℕ → U) (m : Matrix true p) (h : Real σ (.ex j p)) :
    Actual σ (.ex j p) := by
  obtain ⟨x,t⟩ := h
  exact ⟨atom x,by simpa only [Actual,out,comp_update] using (small_same m (update σ j x)).mpr t⟩

theorem inducts (m : Matrix false p) (f : ¬p.free false 1) (σ : ℕ → U) :
    Real σ (Schema.foundation p) := by
  rw [Real,Schema.foundation_real m f]; exact fun step x => wf.induction x step

theorem ext_actual (σ : ℕ → U) : Actual σ Small.extension.form :=
  (small_same Small.extension.mat _).mpr ((Small.spec _).mpr fun r => ext r)

theorem pair_actual (σ : ℕ → U) : Actual σ (.ex 2 Small.pairing.form) := by
  obtain ⟨z,a⟩ := pair (σ 0) (σ 1)
  exact both_ex _ Small.pairing.mat ⟨z,by simpa [Small.spec] using a⟩

theorem union_actual (σ : ℕ → U) : Actual σ (.ex 1 Small.union.form) := by
  obtain ⟨z,a⟩ := union_set (σ 0)
  exact both_ex _ Small.union.mat ⟨z,by simpa [Small.spec] using a⟩

theorem sep_actual (σ : ℕ → U) (m : Matrix true p) (f : ¬p.free false 2) :
    Actual σ (.ex 2 (Source.sep p)) := both_ex _ (Source.sep_small m) (separate m f σ)

open R5KFairOrdinal (Z grid grid_source)

def Gap (σ : ℕ → U) (q : Formula) := (∀ x, Mem V x (σ 2) → ∃ y, Hits σ q x y) ∧
  ∀ z, ∃ x, Mem V x (σ 2) ∧ ∀ y, Mem V y z → ¬Hits σ q x y

theorem gap_iff (m : Matrix true q) (f : ¬q.free false 3) :
    ¬Real σ (Schema.collect q) ↔ Gap σ q := by
  rw [Real,Schema.collect_real m f,Collected,Classical.not_imp]
  push Not; rfl

theorem Gap.ambient_failure (g : Gap σ q) (m : Matrix true q) (fr : ¬q.free false 3) :
    ¬TrueAt (out σ) (Schema.collect q) := by
  intro t
  have e (x y : U) := small_same m (update (update σ 0 x) 1 y)
  simp only [Actual,out,comp_update] at e
  obtain ⟨z,h⟩ := (Schema.collect_real m fr).mp t (by
    intro x a
    obtain ⟨y,k⟩ := g.1 x.1 (readback.mp a).2.2
    exact ⟨atom y,by simpa only [atom_fst (readback.mp a).1,out,TrueAt,EdgeCode.Sat] using (e _ _).mpr k⟩)
  obtain ⟨x,a,j⟩ := g.2 z.1
  obtain ⟨y,b,r⟩ := h (atom x) ((read_atom _ _).mpr a)
  apply j y.1 (readback.mp b).2.2 ((e _ _).mp ?_)
  rw [atom_fst (readback.mp b).1]; exact r
theorem decide_fixed (l : Lose o ρ w) (pay : Pay w (bank L (k+1))) (d : A.depth ≤ L)
    (b : A.depth < k) (τ : α → U) :
    ∃ v g, Step o ρ w v L k g ∧
      (Yes B o ρ v (A.map (out τ)) ↔ N.Holds ambient (out τ) A) ∧
      (No B o ρ v (A.map (out τ)) ↔ ¬N.Holds ambient (out τ) A) := by
  simpa only [fixed_out] using cols.decide_ready (A := A) l pay d b (ready w τ)

theorem paid_gap (g : Gap σ q) (m : Matrix true q) (fr : ¬q.free false 3)
    (l : Lose o ρ w) (pay : Pay w (bank L (k+1))) (d : size (Schema.collect q) ≤ L)
    (b : size (Schema.collect q) < k) :
    ∃ v f, Step o ρ w v L k f ∧ No B o ρ v (tr (out σ) true (Schema.collect q)) ∧
      Trace B o ρ L k v (tr (out σ) true (Schema.collect q)) := by
  let A := R5KLogic.tr id true (Schema.collect q)
  obtain ⟨v,f,t,_,e⟩ := decide_fixed l pay (A := A) d b σ
  have n : No B o ρ v (A.map (out σ)) := by
    apply e.mpr
    unfold A; rw [tr_real (collect_mat m) _ _ (fun _ _ => False),comp_id]
    exact g.ambient_failure m fr
  have r := track A t.lose t.paid d b (ready v σ) n
  simp only [A,tr_map,comp_id] at n r
  exact ⟨v,f,t,n,r⟩

theorem no_bad (s : Source.Base p) (h : TrueAt τ p) (a : Ready w τ)
    (l : Lose o ρ w) (pay : Pay w (bank L k)) (d : size p ≤ L) (b : size p < k) :
    ¬No B o ρ w (tr τ true p) ∧ ¬Trace B o ρ L k w (tr τ true p) := by
  have j : N.Holds ambient τ (tr id true p) := by
    rw [tr_real (matrix s) _ _ (fun _ _ => False),comp_id]; exact h
  refine ⟨cols.no_neg _ j a l pay d b,?_⟩
  simpa only [tr_map,comp_id] using cols.exclude_all (o := o) (ρ := ρ) (k := k) (L := L) a (some_name pay) j

theorem paid (s : Source.Base p) (h : TrueAt τ p) (a : Ready w τ)
    (z : Core B o ρ Q i L w) (pay : Pay w (bank L (k+1))) (d : size p ≤ L) (b : size p < k) :
    ∃ v f, Step o ρ w v L k f ∧ Core B o ρ Q i L v ∧ Pay v (bank L k) ∧
      Yes B o ρ v (tr (shift f ∘ τ) true p) ∧ ¬No B o ρ v (tr (shift f ∘ τ) true p) := by
  obtain ⟨v,f,j,y,n⟩ := cols.decide_ready z.lose pay (A := tr id true p) d b a
  have t : N.Holds ambient τ (tr id true p) := by
    rw [tr_real (matrix s) _ _ (fun _ _ => False),comp_id]; exact h
  rw [tr_map,comp_id] at y n
  exact ⟨v,f,j,z.move j,j.paid,y.mpr t,fun e => n.mp e t⟩

theorem request_paid (a : Ready w τ) (z : Core B o ρ Q i L w) (pay : Pay w (bank L (k+1)))
    (d : 20 ≤ L) (b : 20 < k) :
    ∃ v f, Step o ρ w v L k f ∧ Core B o ρ Q i L v ∧ Pay v (bank L k) ∧
      Yes B o ρ v (tr (shift f ∘ τ) true (Schema.collect request)) ∧
      ¬No B o ρ v (tr (shift f ∘ τ) true (Schema.collect request)) :=
  paid R5KFairParameters.Conflict.source (request_actual τ) a z pay d b

theorem induction_actual (τ : ℕ → Obj) (m : Matrix false p) (f : ¬p.free false 1) :
    TrueAt τ (Schema.foundation p) := by
  rw [TrueAt,Schema.foundation_real m f]; exact fun step x => cols.well.induction x step

theorem induction_paid (a : Ready w τ) (m : Matrix false p) (fr : ¬p.free false 1)
    (z : Core B o ρ Q i L w) (pay : Pay w (bank L (k+1))) (d : size (Schema.foundation p) ≤ L)
    (b : size (Schema.foundation p) < k) :
    ∃ v f, Step o ρ w v L k f ∧ Core B o ρ Q i L v ∧ Pay v (bank L k) ∧
      Yes B o ρ v (tr (shift f ∘ τ) true (Schema.foundation p)) ∧
      ¬No B o ρ v (tr (shift f ∘ τ) true (Schema.foundation p)) :=
  paid (.induction m fr) (induction_actual _ m fr) a z pay d b

theorem grid_paid (a : Ready w τ) (z : Core B o ρ Q i L w) (pay : Pay w (bank L (k+1)))
    (d : 20 ≤ L) (b : 20 < k) :
    ∃ v f, Step o ρ w v L k f ∧ Core B o ρ Q i L v ∧ Pay v (bank L k) ∧
      Yes B o ρ v (tr (shift f ∘ τ) true (Schema.collect grid)) ∧
      ¬No B o ρ v (tr (shift f ∘ τ) true (Schema.collect grid)) :=
  paid grid_source (grid_actual τ) a z pay d b

def Solves (σ : ℕ → U) (q : Formula) := ∃ t, Uniform t ∧ ∀ x, Mem V x (σ 2) →
    ∃ y, dec y = t (dec x) ∧ Hits σ q x y

theorem Solves.actual (h : Solves σ q) (m : Matrix true q) (f : ¬q.free false 3) :
    Actual σ (Schema.collect q) := by
  obtain ⟨_,a,g⟩ := h; obtain ⟨z,j⟩ := a.image (σ 2)
  rw [Actual,TrueAt,Schema.collect_real m f]
  refine fun _ => ⟨atom z,fun x v => ?_⟩
  obtain ⟨y,e,t⟩ := g x.1 (readback.mp v).2.2
  refine ⟨atom y,(read_atom _ _).mpr ((j y).mpr ⟨_,(readback.mp v).2.2,e.symm⟩),?_⟩
  simpa only [Actual,TrueAt,EdgeCode.Sat,out,comp_update,atom_fst (readback.mp v).1] using
    (small_same m (update (update σ 0 x.1) 1 y)).mpr t

end R5KFairEnlarge
