import R5KFairRegularPaid
/-! On regular assignments the original positive sources need no guard. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairRegular
open R5KFairCompile hiding member
open Function R5KLogic R5KLowerGap R5KFairFamilies
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KLowerRestart.FairRun (X graph)

variable {w : World} {o : OrderD} {ρ : Valuation} {k L : ℕ} {p : Formula}

inductive Valid : Formula → Prop where
  | ext : Valid Small.extension.form
  | pair : Valid (.ex 2 Small.pairing.form)
  | union : Valid (.ex 1 Small.union.form)
  | separate {q} : Matrix true q → ¬q.free false 2 → Valid (.ex 2 (Source.sep q))
  | collect {q} : Matrix true q → ¬q.free false 3 → Caps q → Valid (Schema.collect q)
  | induction {q} : Matrix false q → ¬q.free false 1 → Valid (Schema.foundation q)

abbrev Actual (σ : ℕ → U) (p : Formula) := p.Real ambient (fun _ => True) (out σ) (fun _ _ => False)

theorem both_ex {j : ℕ} (σ : ℕ → U) (m : Matrix true p) (h : Real σ (.ex j p)) :
    Real σ (.ex j p) ∧ Actual σ (.ex j p) := by
  refine ⟨h,?_⟩
  obtain ⟨x,t⟩ := h
  exact ⟨x.val,by simpa only [out,comp_update] using (small_same m (update σ j x)).mpr t⟩

theorem Valid.real (h : Valid p) (σ : ℕ → U) : Source.Base p ∧ Real σ p ∧ Actual σ p := by
  cases h with
  | ext =>
    have t : Real σ Small.extension.form := (Small.spec Small.extension).mpr (fun r => R5KFairRegular.ext r)
    exact ⟨.ext,t,(small_same Small.extension.mat σ).mpr t⟩
  | pair =>
    obtain ⟨z,a⟩ := R5KFairRegular.pair (σ 0) (σ 1)
    exact ⟨.pair,both_ex σ Small.pairing.mat ⟨z,by simpa [Small.spec] using a⟩⟩
  | union =>
    obtain ⟨z,a⟩ := union_set (σ 0)
    exact ⟨.union,both_ex σ Small.union.mat ⟨z,by simpa [Small.spec] using a⟩⟩
  | separate m f => exact ⟨.separate m f,both_ex σ (Source.sep_small m) (R5KFairRegular.separate m f σ)⟩
  | induction m f =>
    refine ⟨.induction m f,inducts m f σ,?_⟩
    rw [Actual,Schema.foundation_real m f]
    exact fun step x => family.well.induction x step
  | collect m f c =>
    obtain ⟨z,g⟩ := c σ
    refine ⟨.collect m f,?_,?_⟩
    · rw [Real,Schema.collect_real m f]; exact fun _ => ⟨z,g⟩
    rw [Actual,Schema.collect_real m f]
    refine fun _ => ⟨z.val,fun x a => ?_⟩
    let t : U := ⟨x,a.1.inv a.2⟩
    obtain ⟨y,r,e⟩ := g t a.2
    refine ⟨y.val,⟨z.property,r⟩,?_⟩
    simpa only [out,comp_update,t,EdgeCode.Sat] using (small_same m (update (update σ 0 t) 1 y)).mpr e

theorem Valid.original (h : Valid p) (σ : ℕ → U) (l : Lose o ρ w) (pay : Pay w (bank L k))
    (d : size p ≤ L) (b : size p < k) :
    ¬No B o ρ w (tr (out σ) true p) ∧ ¬Trace B o ρ L k w (tr (out σ) true p) := by
  obtain ⟨s,_,a⟩ := h.real σ
  have j : N.Holds ambient (out σ) (tr id true p) := by
    rw [tr_real (matrix s) _ _ (fun _ _ => False),comp_id]; exact a
  refine ⟨family.no_neg _ j (ready w σ) l pay d b,?_⟩
  simpa only [tr_map,comp_id] using family.exclude_all (o := o) (ρ := ρ) (k := k) (L := L)
    (ready w σ) (some_name pay) j

theorem Valid.restricted (h : Valid p) (σ : ℕ → U) (l : Lose o ρ w) (pay : Pay w (bank L k))
    (d : 3*size p ≤ L) (b : 3*size p < k) :
    ¬No B o ρ w (compileN σ p) ∧ ¬Trace B o ρ L k w (compileN σ p) := by
  obtain ⟨s,r,_⟩ := h.real σ
  apply compiled s σ d b l pay
  rintro q rfl m f g; exact (gap_iff m f).mpr g r

theorem single_valid : Valid (Schema.collect single) := .collect single_mat single_fresh single_caps

end R5KFairRegular
