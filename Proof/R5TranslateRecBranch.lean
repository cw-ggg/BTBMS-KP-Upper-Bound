import R5TranslateRecTape
import R5UpperTranslation

/-! 从真实的倒序行读取辅助公式，分离 sorts 的第四个模式。
程序等式在原数域检查，外部公式等式另证。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TranslateRec
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Encodable
open GapStudy GapStudy.ThreeSort R5UpperChecker R5UpperKB.Machine R5UpperTranslation
noncomputable section
variable {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop} (R : RawModel W)
local notation "M" => RawModel.standardModel

def matrixCode (u : α) := R.left (R.right (R.right (R.right u)))


/-- 源的关系 0 保留给族隶属，两个变量也都是 0。 -/
def historyCode := R.pair (num R 1) (R.pair (num R 0) (R.pair (num R 0) (num R 0)))

def statement (b : Formula) := Tagged.statement (RealClock.Syntax.axiomFor (low b))

def clockProg : Prog (fun n => formulaCode (statement (R5UpperChecker.read n))) :=
  build (pr_code.comp (pr_clock_statement.comp pr_read))

def Matches (u : α) := R.left u = clockProg.val R (matrixCode R u)

def Branch (u : α) := Run R (leafTest pr_sorts) u ∧ Matches R u

theorem pr_branch : Raw.PRPred Branch := by
  exact (pr_run (leafTest pr_sorts) Raw.PR.id).and
    (Raw.PR.id.left.eq (clockProg.pr.comp Raw.PR.id.right.right.right.left))

theorem split_leaf {u : α} (l : Leaf R u) : Branch R u ∨
    Run R (leafTest pr_number) u ∨ (Run R (leafTest pr_sorts) u ∧ ¬Matches R u) ∨
    Run R (leafTest pr_logic) u := by
  rcases l with a|b|c
  · exact .inr (.inl a)
  · by_cases e : Matches R u
    · exact .inl ⟨b,e⟩
    exact .inr (.inr (.inl ⟨b,e⟩))
  exact .inr (.inr (.inr c))

theorem matrix_std (p : Formula) (a : Aux) :
    matrixCode M (encode (p,a)) = formulaCode a.2.2.1 := by
  rcases a with ⟨x,y,b,c⟩
  simp only [matrixCode,proj₁,proj₂,encode_prod_val,val,tag,Nat.unpair_pair]; rfl

theorem history_std (p : Formula) (a : Aux) :
    matrixCode M (encode (p,a)) = historyCode M ↔ a.2.2.1 = Formula.rel 0 0 0 := by
  rw [matrix_std]
  change encode a.2.2.1 = encode (Formula.rel 0 0 0) ↔ _
  exact Encodable.encode_injective.eq_iff

theorem branch_std (p : Formula) (a : Aux) :
    Branch M (encode (p,a)) ↔ p = statement a.2.2.1 := by
  have m : Matches M (encode (p,a)) ↔ p = statement a.2.2.1 := by
    rw [Matches,matrix_std,clockProg.std,read_code,proj₁,encode_prod_val,tag,Nat.unpair_pair]
    exact (show encode p = encode (statement a.2.2.1) ↔ _ from Encodable.encode_injective.eq_iff)
  refine ⟨fun h => m.mp h.2, fun h => ⟨?_,m.mpr h⟩⟩
  apply (run_std _ _).mpr
  have k : sorts a p := .inr (.inr (.inr (.inl h)))
  simpa using k

theorem branch_put (p : Low) (x y : ℕ) (c : Formula) :
    Branch M (encode (Tagged.statement (RealClock.Syntax.axiomFor p),x,y,put p,c)) := by
  rw [branch_std,statement,low_put]

theorem row_syntax {h i : α} (ok : Check R h) (pos : i < R.S (top R h))
    (b : Branch R (slot R h i)) :
    Base R h i 2 (stmt R h i) ∧
    stmt R h i = clockProg.val R (matrixCode R (slot R h i)) ∧
    Syntax R (R.left (R.right (slot R h i))) (matrixCode R (slot R h i)) ∧
    Inspect R (R.left (R.right (slot R h i))) (matrixCode R (slot R h i)) := by
  have a := (ok.step R pos).2.1
  exact ⟨.inl ⟨rfl,rfl,.inr (.inl b.1)⟩,b.2,a,a.root R⟩

open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open R5UpperKB R5AdmissibleModel
variable {U : Type} [Nonempty U] {V : Relation U} (L : Layer V)
  [LinearOrder (N L)] [_root_.Zero (N L)] (r : RawModel (E L))

/-- 同一头的矩阵码和递归公理生成程序输出都有内部集合图，输出与原行比较。 -/
theorem branch_graphs {h : N L} (ok : Accepted L D h) :
    ∃ u v, GraphOf L (fun i => matrixCode r (slot r h i)) u ∧
      GraphOf L (fun i => clockProg.val r (matrixCode r (slot r h i))) v ∧
      ∀ i : N L, Mem (inL V) i.val (r.S (top r h)).val →
        (Branch r (slot r h i) ↔ Run r (leafTest pr_sorts) (slot r h i) ∧
          Graph.Entry (inL V) v i.val (stmt r h i).val) ∧
        ∀ b : N L, Graph.Entry (inL V) u i.val b.val →
          Inspect r (r.left (r.right (slot r h i))) b := by
  have p := slotProg.pr.right.right.right.left
  obtain ⟨u,a⟩ := slice L r p h
  obtain ⟨v,c⟩ := slice L r (clockProg.pr.comp p) h
  refine ⟨u,v,a,c,?_⟩
  intro i pos
  refine ⟨and_congr Iff.rfl (c i (stmt r h i)).symm,?_⟩
  intro b e
  rw [(a _ _).mp e]
  exact ((accepted_rows L r ok).2.1 i pos).2.1.root r

end
end R5TranslateRec
