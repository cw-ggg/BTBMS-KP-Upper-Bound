import R5KFairOrdinalPaid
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

theorem only_collection (s : Source.Base p) (h : ¬Real σ p) :
    ∃ q, p = Schema.collect q ∧ Matrix true q ∧ ¬q.free false 3 ∧ ¬Slim (Family σ q) ∧ Gap σ q := by
  cases s with
  | ext => exact (h ((Small.spec Small.extension).mpr (fun r => ext r))).elim
  | pair =>
    obtain ⟨z,a⟩ := pair (σ 0) (σ 1)
    exact (h ⟨z,by simpa [Small.spec] using a⟩).elim
  | union =>
    obtain ⟨z,a⟩ := union_set (σ 0)
    exact (h ⟨z,by simpa [Small.spec] using a⟩).elim
  | separate m f => exact (h (separate m f σ)).elim
  | induction m f => exact (h (inducts m f σ)).elim
  | collect m f =>
    have g := (gap_iff m f).mp h
    exact ⟨_,rfl,m,f,g.wide,g⟩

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

open R5KFairFamilies (single single_mat single_fresh withOmega double_mat double_fresh)

theorem duo_value {x y : U} {t : ℕ} (a : t ≠ 0) (b : t ≠ 1) (c : t ≠ 4) :
    Hits σ (R5KFairParameters.duo 0 1 t) x y ↔ dec y = {dec x,dec (σ t)} := by
  have e := R5KFairParameters.Conflict.duo_read (V := V) (σ := update (update σ 0 x) 1 y)
    (i := 0) (j := 1) (t := t) (by decide) (by decide) c
  rw [update_self,update_of_ne (show (0:ℕ) ≠ 1 by decide),update_self,update_of_ne b,update_of_ne a,double_iff] at e
  exact e

theorem single_value {x y : U} : Hits σ single x y ↔ dec y = {dec x,dec x} := by
  rw [← double_iff]
  simp (disch := decide) only [Hits,Real,single,every_real,bel,Formula.Real,update_self,update_of_ne,
    Graph.Double,Mem,or_self]
  exact ⟨fun h t => ⟨h.2 t,fun e => e.symm ▸ h.1⟩,fun h => ⟨(h x).mpr rfl,fun t => (h t).mp⟩⟩

theorem single_slim (σ : ℕ → U) : Slim (Family σ single) := by
  apply ((decode (σ 2)).thin.wraps true small).sub
  rintro _ ⟨x,y,m,r,rfl⟩; exact ⟨_,m,(single_value.mp r).symm⟩

theorem duo_slim (σ : ℕ → U) {t : ℕ} (a : t ≠ 0) (b : t ≠ 1) (c : t ≠ 4) :
    Slim (Family σ (R5KFairParameters.duo 0 1 t)) := by
  apply ((decode (σ 2)).thin.duo (dec (σ t))).sub
  rintro _ ⟨x,y,m,r,rfl⟩; exact ⟨_,m,((duo_value a b c).mp r).symm⟩

theorem total_actual (m : Matrix true q) (f : ¬q.free false 3)
    (t : ∀ x, Mem V x (σ 2) → ∃ y, Hits σ q x y) (r : Slim (Family σ q)) :
    Actual σ (Schema.collect q) := by
  obtain ⟨z,d⟩ := r.cover
  rw [Actual,TrueAt,Schema.collect_real m f]
  refine fun _ => ⟨atom z,fun x a => ?_⟩
  obtain ⟨y,k⟩ := t x.1 (readback.mp a).2.2
  refine ⟨atom y,(read_atom _ _).mpr (d y ⟨_,_,(readback.mp a).2.2,k,rfl⟩),?_⟩
  simpa only [Actual,TrueAt,EdgeCode.Sat,out,comp_update,atom_fst (readback.mp a).1] using
    (small_same m (update (update σ 0 x.1) 1 y)).mpr k

theorem single_actual (σ : ℕ → U) : Actual σ (Schema.collect single) := by
  apply total_actual single_mat single_fresh _ (single_slim σ)
  intro x _; exact ⟨_,single_value.mpr (dec_code ((decode x).two (decode x)))⟩

theorem double_actual (σ : ℕ → U) : Actual σ (Schema.collect withOmega) := by
  have r := duo_slim σ (t := 2) (by decide) (by decide) (by decide)
  apply total_actual double_mat double_fresh _ r
  intro x _
  exact ⟨_,(duo_value (t := 2) (by decide) (by decide) (by decide)).mpr
    (dec_code ((decode x).two (decode (σ 2))))⟩

end R5KFairOrdinal
