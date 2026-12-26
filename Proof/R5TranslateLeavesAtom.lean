import R5TranslateLeavesRows
import R5TranslateLeavesSearch

/-! 非标准 `runIndex` 的关系原子与原满足表。 -/
set_option autoImplicit false
namespace R5TranslateLeaves
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R5UpperTranslation R5AdmissibleSemantics
open R5AdmissibleModel R5UpperKB R5TruthArithmetic
open R5UpperTruth (Frame Build)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
  [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L)) (F : Frame L)

/-- 原码为 `runIndex c` 的关系，三个槽分别读入该索引和原两实参。 -/
def matrixRun (e x y : ℕ) := positive (fuel D) e x y

theorem read_run {e x y : ℕ} (he : e < 9) (hx : x < 9) (hy : y < 9)
    {c : N L} {ρ : ℕ → N L} (code : ρ e = name R c)
    (η : ℕ → N L → Prop) :
    (matrixRun e x y).Real (R5UpperTruth.test L) (Reals L.source) ρ η ↔
      Graph R c (ρ x) (ρ y) := by
  simp only [matrixRun,positive_real _ _ _ _ he hx hy,code,Graph,Machine.Yes,pair_eq L R]
  rfl

theorem read_body {e x y : ℕ} (he : e < 9) (hx : x < 9) (hy : y < 9)
    {c : N L} {ρ : ℕ → N L} (code : ρ e = name R c)
    {τ : ℕ → F.C} (w : τ 3 = omegaC F) (z : τ 0 = headC F)
    (slot : ∀ i, (matrixRun e x y).free false i → τ (R5TruthArithmetic.num i) = numC F (ρ i)) :
    EdgeCode.Sat (R5TruthArithmetic.carrier F) (R5TruthArithmetic.body (matrixRun e x y)) τ ↔
      Graph R c (ρ x) (ρ y) :=
  (body_real F _ τ ρ (fun i => real F (τ (R5TruthArithmetic.set i))) w z slot (fun _ _ => rfl)).trans
    (read_run R he hx hy code _)

theorem table_run {e x y : ℕ} (he : e < 9) (hx : x < 9) (hy : y < 9)
    {n : Obj V} (fin : FiniteOrd (inL V) n) {σ : ℕ → Obj V} (k : ∀ i, Mem (inL V) (σ i) n) :
    ∃ f, Build (inL V) n σ (R5TruthArithmetic.body (matrixRun e x y)) f ∧ Well (inL V) f n ∧
      ∀ v, Mem (inL V) v F.d → Thin.Graph.OnDomain (inL V) v n →
      ∀ τ : ℕ → F.C, Truth.Match (inL V) F.c v σ τ → τ 3 = omegaC F → τ 0 = headC F →
      ∀ (c : N L) (ρ : ℕ → N L), ρ e = name R c →
      (∀ i, (matrixRun e x y).free false i → τ (R5TruthArithmetic.num i) = numC F (ρ i)) →
      (Thin.Graph.Entry (inL V) F.t f v ↔ Graph R c (ρ x) (ρ y)) := by
  obtain ⟨f,b⟩ := R5UpperTruth.build L.H.innerCore (body_matrix (matrixRun e x y)) fin σ
  have h := R5UpperTruth.interpret L.H.innerCore F.row b fin k
  exact ⟨f,b,h.1,fun v m d τ t w z _ _ eq a =>
    (h.2 v m d τ t).trans (read_body R F he hx hy eq w z a)⟩

end
end R5TranslateLeaves
