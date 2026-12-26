import R5TranslateCombinedEval
import R5TranslateLowView
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5TranslateRepresent
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB R5TranslateVerified
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse Truth
open R5AdmissibleModel R5AdmissibleSemantics R5TranslateLow
open R5UpperTruth (Frame MemAt memAt_iff)
open R5TranslatePool (Diagram AtomRule Maps entries)
open R5TranslateRows (Decoder succ)
open R5TranslateSymbols (ruleFor)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)}
    {F : Frame L} {G : L.M} {J : F.Context G}
    {A : AtomRule (inL V)} {Q : Diagram R A} {Y : Obj V}
    {b i e p q x y n u o : N L} {a d t f g v w r : Obj V} {σ τ : Env L} {s : Bool}

/-- 两个域槽同值。其余前缀槽只要求作为二元数图读出相同。 -/
def Prefix (J : F.Context G) (w : Obj V) :=
  (∀ j, j ≤ 1 → Graph.Entry (inL V) w (J.σ j) (domain F j)) ∧
  ∀ k, Mem (inL V) k J.n → ∀ X Y, Graph.Entry (inL V) w k X → Graph.Entry (inL V) J.v k Y →
    ∀ x y : N L, Graph.Entry (inL V) X x.val y.val ↔ Graph.Entry (inL V) Y x.val y.val

/-- 时钟矩阵只读族 0 及编号大于 3 的族。其余类型不作删减。 -/
def Slots (R : RawModel (E L)) (s : Bool) (e q : N L) (τ σ : Env L) (w v : Obj V) :=
  ∀ j, j ≤ 2 → ∀ z, z < width R q → (j = 2 → s = true → z = R.zero ∨ num R 3 < z) →
    Common (inL V) w v (τ false (dest R j e z)) (σ false (dest R j e z))

/-- 任意内部子式，左右可用不同双槽环境。 -/
def Transfer (J : F.Context G) (Q : Diagram R A) (d t : Obj V) :=
  ∀ {s b i p e n σ τ v f w g}, Cursor R s b i p →
    Reading F Q e (moved R s i p) n σ v f → Sub (inL V) J.v v →
    Q.I (code R e (moved R s i p)) n.val τ g → Mem (inL V) w d → Graph.OnDomain (inL V) w n.val →
    Prefix J w → Slots R s e (moved R s i p) τ σ w v →
    (Graph.Entry (inL V) t g w ↔ Graph.Entry (inL V) F.t f v)
end
end R5TranslateRepresent
