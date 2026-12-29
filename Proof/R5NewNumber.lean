import R5NewNumberLaws
import R5NewNumberMatrix
import R5NewNumberBridge
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewNumber
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation
open R5NewClock.Proof R5NewClock.Proof.Pool R5TranslateVerified
open R5TranslateEnd (mark)
variable {M : Model} [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred}
    {D : Basis M} [OrderedBasis D] {W : Scope D} {A : Frame W}
    {B F : Bool → Obj D} {V : Obj D → Obj D → Obj D → Prop} {L : Obj D → Obj D → Prop}
    {g : Obj D} {p q x y k : M.N}

/-- 原算术叶的三个分支，含任意内部深度的概括矩阵。 -/
theorem valid (P : Pool W B F) (w : W.has g) (e : Table R A B F g V L)
    (T : R5NewNumber.Tags R A B V) {u : M.N} (h : R5TranslateVerified.Number R u) :
    Valid D (domain F) g (R.left u) := by
  rcases h with ⟨p,l⟩|l|⟨b,l⟩
  · exact Eval.pa T P e p l
  · exact Eval.induction T (R.right u) P e l
  exact matrix P w e T (x:=R.left (R.right u)) b l

/-- 沿用时钟真表的三类标签，无须另取算术模型。 -/
theorem clock (P : Pool W B F) (w : W.has g) (e : Table R A B F g V L)
    {a : Obj D} (t : R5NewClock.Proof.Tags R A B V a) {u : M.N} (h : R5TranslateVerified.Number R u) :
    Valid D (domain F) g (R.left u) := valid P w e (ofClock t) h

end R5NewNumber
