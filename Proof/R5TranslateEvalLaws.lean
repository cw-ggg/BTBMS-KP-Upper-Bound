import R5TranslateEvalPlain
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TranslateEval
open OneY.PairPTO OneY.PairPTO.ACA R5UpperTranslation R5UpperKB.Machine
open R5TranslateVerified (twice twice_zero twice_succ pr_twice plainProg Plain)
open Raw (PR PRPred Func Pred)
open Nat.Partrec (Code)
open scoped Classical
noncomputable section
local notation "M" => RawModel.standardModel
variable {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop} (R : RawModel W)
open R5TranslateLeaves (T B)
open R5TranslateLeaves (PairLaw layer_pair)
open R5UpperChecker (checker)

theorem patch {a : Test bounded} {c : Code} (hc : Calibration.NoSearch c)
    (h : ∀ k x y, (∃ t, R5TranslateSymbols.Hit R a k x y t) ↔ run R k (R.pair x y) R.one)
    (hp : PairLaw R) (k x y : α) :
    (∃ t, R5TranslateSymbols.Hit R (R5TranslateSymbols.patch a hc) k x y t) ↔
      run R k (R.pair x y) R.one := by
  by_cases e : k = num R (indexOf c)
  · subst k
    exact (R5TranslateSymbols.correct R a hc x y).trans ((R.test c _ _).trans (text R hp _ _ _).symm)
  exact (exists_congr (R5TranslateSymbols.kept R a hc e _ _)).trans (h k x y)

open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open R5AdmissibleModel R5UpperKB R5TranslateNumber
open R5TranslateImp (runs Correct)
open OneY.PairPTO.ACA.Second
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] (r : RawModel (E L))

theorem runs_iff (k x y : N L) : runs (Fuel P) k x y ↔ run r k (r.pair x y) r.one := by
  have e : (∃ t, Yes r P k x y t) ↔ _ := exists_congr (yes r k x y)
  simp only [Yes,pair_eq L r] at e
  rw [pair_eq L r]; exact e

theorem graph_iff (k x y : N L) : R5TranslateNumber.graph r P k x y ↔ run r k x y := by
  rw [R5TranslateNumber.graph,toName]
  have e := exposed r (layer_pair r) k x y
  simp only [Yes,pair_eq L r] at e
  exact e

theorem faithful (k : ℕ) : Agrees r P k := by
  funext x y
  have e := agrees r (layer_pair r) k x y
  simp only [Yes,pair_eq L r] at e
  exact propext e

theorem correct : Correct r (Fuel P) := by
  intro j _ x y
  exact Iff.of_eq (congrFun (congrFun (faithful r j) x) y)

theorem laws {c : N L} (p : Plain r c) (d : N L) : Laws r P c d := by
  constructor <;> simp only [graph_iff]
  · exact fun _ _ _ => unique r
  · exact total r p
  · exact runs_iff r c
  · simp only [R5TranslateNumber.join,toJ,R5TranslateVerified.T.eval,r.left_pair,r.right_pair]
    exact runJ r c d
  · simp only [R5TranslateNumber.comp,toC,R5TranslateVerified.T.eval,r.left_pair,r.right_pair]
    exact runC r c d
  · simp only [R5TranslateNumber.recu,toI,R5TranslateVerified.T.eval,r.left_pair,r.right_pair]
    exact runI0 r c d
  · simp only [R5TranslateNumber.recu,toI,R5TranslateVerified.T.eval,r.left_pair,r.right_pair]
    exact runIS r c d
  simp only [R5TranslateNumber.search,toS,R5TranslateVerified.T.eval]
  exact runS r c

theorem core : Core r P := by
  refine ⟨faithful r _,faithful r _,?_,?_,faithful r _⟩
  · intro x y; rw [graph_iff,run0]
  intro x y; rw [graph_iff,run1]

theorem fixed (p : Formula) : Form.Matches r P p := by
  induction p with
  | eq | mem => trivial
  | rel => exact faithful r _
  | neg _ a | ex _ _ a | exSet _ _ a => exact a
  | and _ _ a b => exact ⟨a,b⟩

theorem sentence (F : R5UpperTruth.Frame L) (z : N L) (p : Plain r (r.left z)) (ρ : Env L) :
    Form.eval r P z F Form.sentence ρ :=
  Form.sentence_true F z ρ (core r) (fixed r _) (fixed r _) (laws r p _)

end
end R5TranslateEval
