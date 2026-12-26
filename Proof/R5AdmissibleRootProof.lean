import R5AdmissibleRootRank
import ThreeSort.Standard

/-! 使用原三类演算的下降句。检验器的句法正确性与标准模型分开。 -/
set_option autoImplicit false
namespace R5AdmissibleRoot
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap

variable {c : Checker} {T : Set Formula}

def NoPath (d : Option ℕ) (r : ℕ) := liftFormula (Descent.descending d r).neg

/-- 完备性和可靠性仅涉及末句和演算，不在检验器中测试序型或良基性。 -/
def Proofs (c : Checker) (T : Set Formula) := ∀ d : Option ℕ, ∀ r,
  (∃ p, c.verify p (Nat.pair (d.elim 0 Nat.succ) r)) ↔
    Derives (calculus base woAll) T (NoPath d r)

def Standard (T : Set Formula) := ∀ p ∈ T, Valid (Tagged.assign ordinary) (fun _ => True) p

theorem project (low : Tagged.T 0 ⊆ T) (Q : Declared.Order) (pr : derives T Q) :
    Derives (calculus base woAll) T (NoPath Q.dom Q.rel) := by
  apply OneY.PairPTO.ACA.Second.complete
  intro U _ W D ne b g
  obtain ⟨h,_⟩ := (Tagged.T_models (d:=0) ne).mp (fun a d => g a (low d))
  apply (lift_valid h ne _).mpr
  have v := (lift_valid h ne (Descent.declaredWO Q.dom Q.rel)).mp (sound pr b g)
  exact fun σ η t => (v σ η t).2

theorem Proofs.covers (pr : Proofs c T) (low : Tagged.T 0 ⊆ T) : Covers c (derives T) :=
  fun Q q => (pr Q.dom Q.rel).mpr (project low Q q)

theorem recode_head (h : ℕ) : Nat.pair ((dom h).elim 0 Nat.succ) (rel h) = h.unpair.2 := by
  have e : (dom h).elim 0 Nat.succ = tag h := by
    unfold dom
    cases tag h <;> simp
  rw [e]
  exact Nat.pair_unpair _

theorem Proofs.sound (pr : Proofs c T) (std : Standard T) : Sound c := by
  intro h a
  have p := (pr (dom h) (rel h)).mp ⟨h.unpair.1,by rw [recode_head]; exact a⟩
  have v := (lift_back ordinary _).mp (OneY.PairPTO.ACA.Second.sound p
    (base_back all_arithmetic) std)
  have m : ModelOf paBase standard (Reals ordinary) := all_arithmetic
  have ind := (Descent.descent_iff m (dom h) (rel h)).mp
    (v (fun _ => 0) (fun _ _ => False) (fun _ => all_reals _))
  exact ⟨ind (Acc (edge h)) (all_reals _) fun x ih => Acc.intro x ih⟩

theorem size_root (pr : Proofs c T) (low : Tagged.T 0 ⊆ T) (std : Standard T) :
    Fragments.size convention T ≤ position (pr.sound std) [] :=
  at_root (positions (pr.sound std)) (pr.covers low)

theorem size_strict (pr : Proofs c T) (low : Tagged.T 0 ⊆ T) (std : Standard T)
    (k : Implementation c) : Fragments.size convention T < (declared k (pr.sound std)).otp :=
  (size_root pr low std).trans_lt (root_strict k _)

/-- 把任一部分递归证明核验器变成本原递归头。p 打包原证明及核验时间界。 -/
def machine (z : Nat.Partrec.Code) : Checker where
  verify p e := yes (indexOf z) p.unpair.1 e p.unpair.2
  pr := pr_yes (Primrec.const _) (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
    Primrec.snd (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))

theorem machine_accepts (z : Nat.Partrec.Code) (e : ℕ) :
    (∃ p, (machine z).verify p e) ↔ ∃ b, 1 ∈ z.eval (Nat.pair b e) := by
  simp only [machine,yes,indexOf,Denumerable.ofNat_encode,Nat.Partrec.Code.evaln_complete]
  constructor
  · rintro ⟨p,a⟩
    exact ⟨p.unpair.1,p.unpair.2,a⟩
  · rintro ⟨b,t,a⟩
    exact ⟨Nat.pair b t,by simp only [Nat.unpair_pair]; exact a⟩

theorem machine_proofs (z : Nat.Partrec.Code)
    (ok : ∀ d : Option ℕ, ∀ r,
      (∃ b, 1 ∈ z.eval (Nat.pair b (Nat.pair (d.elim 0 Nat.succ) r))) ↔
        Derives (calculus base woAll) T (NoPath d r)) : Proofs (machine z) T :=
  fun d r => (machine_accepts z _).trans (ok d r)

end R5AdmissibleRoot
