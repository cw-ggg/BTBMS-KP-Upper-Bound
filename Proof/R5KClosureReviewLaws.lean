import R5KClosureReviewOrder

/-! 只有层内 KB 比较、边可靠性和总序主键三条纯算术事实要传递。 -/
set_option autoImplicit false
namespace R5KClosureReview
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA Geo Transfer PlanLanguage Raw
open R5KClosure R5KClosure.Laws
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} {P : N → Prop}

open Term in
def descent (f b c s : ℕ) :=
  let k := v 0
  let x := v 1
  let i := v 2
  let a := value x (app 3 i)
  let d := value x i
  let j := app 0 a
  let base := (eqt j k).and (Laws.test b (app 1 a) (app 1 d))
  let next := (eqt j k).neg.and ((Laws.test c j k).and (Laws.test s a d))
  arr (Laws.test f k x) (arr (Laws.lt (app 3 i) (app 0 x)) ((eqt j (app 0 d)).and (alt base next)))

theorem descent_real (R : RawModel W) (q : Fits R) (f b c s : ℕ) (ρ : ℕ → N) :
    (descent f b c s).Real W P ρ ↔ Desc R (W f (ρ 0))
      (branch R (W b) (W c) (W s) (ρ 0)) (ρ 1) (ρ 2) := by
  simp only [descent,Laws.lt,Laws.test,eqt,value,d,real_arr,real_alt,Fml.Real,
    real_atom (chart R q),PlanLanguage.read,Term.val,chart,ops,R.less,Desc,Raw.len,Raw.digit,branch,ne_eq]

structure Rules (R : RawModel W) (f b c s : ℕ) : Prop where
  kb : ∀ k x y, slice R.toRaw s k x y → GuardKB.Lt (W f k) (Raw.len R) (Raw.digit R) x y
  edge : ∀ k x i, Desc R (W f k) (branch R (W b) (W c) (W s) k) x i
  primary : ∀ x y, W s x y → ¬R.left y < R.left x

variable (B C : Presentation) (c : PrimrecRel C.lt)

abbrev idx := indexOf (program B C c).index

theorem natural {f : ℕ} (e : standard f = ok B C) :
    Rules RawModel.standardModel f (indexOf B.index) (indexOf C.index) (idx B C c) where
  kb k x y := by
    rw [e]
    change standard (indexOf (program B C c).index) (Nat.pair k x) (Nat.pair k y) → line B C k x y
    rw [standard_order]
    exact (total_pair B C k x y).mp
  edge k x i := by
    rw [e,idx,standard_order,standard_order,standard_order]
    exact descend B C k x i
  primary x y := by
    rw [idx,standard_order]
    change total B C x y → ¬ lab y < lab x
    rintro (l|⟨l,_⟩)
    · exact l.not_gt
    exact not_lt.mpr l.le

theorem transfer (R : RawModel W) (h : Transfer standard W P) :
    ∃ f, Rules R f (indexOf B.index) (indexOf C.index) (idx B C c) := by
  obtain ⟨f,e⟩ := h.pr (ok_pr B C c)
  have nat := natural B C c e
  obtain ⟨p,_,_,u⟩ := Laws.pure f (idx B C c) (indexOf B.index)
  have a : (descent f (indexOf B.index) (indexOf C.index) (idx B C c)).Pure := by
    simp [descent,arr,alt,eqt,Laws.lt,Laws.test,Fml.Pure,atom_pure]
  have t := fits h R
  refine ⟨f,?_⟩
  constructor
  · intro k x y
    exact (kb_real R t _ _ (env k x y) (P:=P)).mp
      (h.truth _ p (fun ρ => (kb_real _ fit_nat _ _ ρ).mpr (nat.kb _ _ _)) _)
  · intro k x i
    exact (descent_real R t _ _ _ _ (env k x i) (P:=P)).mp
      (h.truth _ a (fun ρ => (descent_real _ fit_nat _ _ _ _ ρ).mpr (nat.edge _ _ _)) _)
  · intro x y
    exact (primary_real R t _ (env x y y) (P:=P)).mp
      (h.truth _ u (fun ρ => (primary_real _ fit_nat _ ρ).mpr (nat.primary _ _)) _)
end
end R5KClosureReview
