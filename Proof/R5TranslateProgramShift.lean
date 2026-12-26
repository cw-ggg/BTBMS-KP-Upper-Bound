import R5TranslateProgram
import R5TranslateShiftsRule

/-! 扩张与换槽都在 ruleFor 的同一张完整图及其前缀准入关系上求证。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5TranslateProgram
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB R5TranslateEnd R5TranslateImp R5TranslatePool
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse
open R5AdmissibleModel R5AdmissibleSemantics
open R5TranslateSymbols (P fuel ruleFor equality)
open R5TranslateRows (Shifts Expand)
open R5TranslateExpand (Needed)
open R5TranslateShifts (Templates)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    {F : R5UpperTruth.Frame L} {G : L.M} {J : F.Context G}
    [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)}
    {C : Machine.Parts R5UpperChecker.checker} {A : AtomRule (inL V)} {b : Bool} {h d : N L}

theorem wiring (v : Data J R C h b d) (k : Needed R h) (all : Supplies A J.n L)
    (t : Templates A J.n) (W : DiagramFor J R A h d) :
    Shifts R h (I J W) ∧ ∀ cap, Expand R h cap (I J W) := by
  have ok := (R5TranslateSymbols.strict R v.base).1
  exact ⟨R5TranslateShifts.shifts_rule J W v.shared ok t,
    fun _ => R5TranslateExpand.expand W (R5TranslateSymbols.totalFor J R A all _ _) ok k⟩

/-- 给定一个模板扩展，只把该图上的原叶判据留给调用者。 -/
theorem Terminal.of_templates {W : DiagramFor J R A h d} {T S q f : Obj V}
    (e : Terminal J R A h b d W T S q f) (v : Data J R C h b d) (k : Needed R h)
    (all : Supplies A J.n L) (t : Templates A J.n) (ax : LeavesAt J W h) :
    ¬∃ X, Mem (inL V) X F.B.D.val ∧ J.Describes X := by
  obtain ⟨u,w⟩ := wiring v k all t W
  exact e.reject ⟨u,w _,ax⟩

end
end R5TranslateProgram
