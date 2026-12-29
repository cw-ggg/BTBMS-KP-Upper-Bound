import Refutation.Obstruction
import OneYTruth.ACA.UniformPR

/-! 上游 Refutation.Reduction 的可枚举数公理版本。 -/
set_option autoImplicit false
namespace R5NewLogic
open GapStudy GapStudy.Refutation GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second

def arithmetic : ℕ → Low
  | 0 => firstZero
  | 1 => beforeSucc
  | n+2 => embed (paAt n) id id

def basis : Set Formula := {p | p = law inductionAx ∨ ∃ i, p = law (arithmetic i)}

theorem numeric_of {M : Model} (l : LowRealCA M) (i : I M)
    (t : ∀ n, ∀ a : Env M, (arithmetic n).eval a) : Numeric M := by
  obtain ⟨n⟩ := M.num
  obtain ⟨c⟩ := M.fam
  obtain ⟨X⟩ := M.real
  refine ⟨⟨_,X,rfl⟩,?_⟩
  intro p hp
  cases hp with
  | number h =>
    rw [← paAt_range] at h
    obtain ⟨j,rfl⟩ := h
    exact (low_iff M _).mp (t (j+2))
  | comp _ a => exact Inner.lower_full l _ _ _ a
  | induction =>
    apply induction_valid
    rintro _ ⟨Y,rfl⟩ h
    let a : Env M := ⟨fun _ => n,fun _ => Y,fun _ => c⟩
    let p : Low := .all .num (.imp (.rel lessIndex 0 1) (.mem 0 0))
    obtain ⟨Q,u⟩ := l p a
    have e (x : M.N) : M.lower x Q ↔ ∀ y, M.pred lessIndex y x → M.lower y Y :=
      (u x).trans (forall_congr' fun y => Low.imp_eval _ _ _)
    have all : ∀ x, M.lower x Q := by
      apply i
      · intro z b
        apply (e _).mpr
        intro y f
        have d : firstZero.eval _ := t 0 ((a.bind .num y).bind .num z)
        exact ((Low.imp_eval _ _ _).mp d b f).elim
      intro x y b g
      apply (e _).mpr
      intro z f
      by_cases d : z=x
      · subst z
        exact h x ((e _).mp g)
      have v : beforeSucc.eval _ := t 1 (((a.bind .num z).bind .num y).bind .num x)
      simp only [beforeSucc,Low.imp_eval] at v
      exact (e _).mp g z (v b f d)
    exact fun x => h x ((e x).mp (all x))

def Reflected (p : Low) : Prop :=
  ∀ M : Model, Numeric M → LevelCA M 1 → ∀ a : Env M, p.eval a

theorem reduce {p : Low} (h : Reflected p) :
    Derives (calculus basis woAll) (Tagged.Family 1) (law p) := by
  apply OneY.PairPTO.ACA.Second.complete
  intro U _ W D ne b t
  obtain ⟨s,a⟩ := (Tagged.T_models ne).mp ((Tagged.Family_models ne).mp t)
  have u (q : Low) (e : law q ∈ basis) : ∀ v : Env (Tagged.model s), q.eval v :=
    (Tagged.statement_iff s ne _).mp (b _ e)
  have j := numeric_of (both_outputs.mp a).1 (induction_of (u inductionAx (.inl rfl)))
    (fun n => u _ (.inr ⟨n,rfl⟩))
  exact (Tagged.statement_iff s ne _).mpr (h _ j a)

variable {S : Site} (M : Worlds S)

def ArithmeticOK := ∀ i, ∀ ⦃w⦄ (a : M.Args w), M.low M.upper a (arithmetic i)

theorem force {p : Low} (h : Reflected p) (n : ArithmeticOK M) (i : M.Induction)
    (c : M.Adequate 1) : M.lang.Valid (law p) := by
  refine M.lang.sound ?_ (M.family c) (reduce h)
  rintro _ (rfl|⟨k,rfl⟩)
  · exact (M.statement_iff _).mpr (fun _ a => M.ordinary_induction i a)
  exact (M.statement_iff _).mpr (n k)

theorem exclude {q : Primitive.Presented}
    (h : ∀ A : Model, Numeric A → LevelCA A 1 → HasMin A q.declared)
    (n : ArithmeticOK M) (i : M.Induction) (c : M.Adequate 1) {w : S.W}
    {X : M.R.D w} (b : M.Bad q X) : False :=
  M.impossible b (force M (fun A m j => prevent_of (h A m j)) n i c)
end R5NewLogic
