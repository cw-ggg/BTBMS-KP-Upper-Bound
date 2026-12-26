import R5CAQuery
import R5TranslateRepresentAtom
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5CA
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB R5TranslateVerified
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse Truth BoundedDef
open R5AdmissibleModel R5AdmissibleSemantics
open R5UpperTruth (Frame MemAt EqualTruth Both memAt_iff)
open R5TranslatePool (Diagram AtomRule Maps)
open R5TranslateRows (Decoder succ)
open R5TranslateLow
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)}
    {F : Frame L} {G : L.M} {J : F.Context G}
    {A : AtomRule (inL V)} {Q : Diagram R A} {Y : Obj V}
    {p q x y d w n b e i : N L} {f g v u z : Obj V} {σ : Env L}
open R5TranslateProgram (DiagramFor)
open R5TranslatePool (entries)
open R5TranslateCombined.Eval (Setup Pending Direct)
open R5TranslateRepresent (Routes Transfer)
open R5TranslateRec (matrixCode)
open R5TranslateEval (P)
open R5TranslateSymbols (Compatible)
variable {h : N L} {r T S c : Obj V} {flag : Bool} {W : DiagramFor J R (entries L r) h d}

/-- 由同一实图取得迁移定理中独立于小表的全部检验。 -/
theorem inputs (a : Setup J R P h b r flag d W T S c) :
    Decoder R W.d T W.I ∧ Tags J W ∧ Routes J r ∧ Compatible R J d (R.right (R.right h)) :=
  ⟨a.placed.view.decode,tags a.agreed _ W,⟨a.routing.inside,a.routing.one⟩,a.agreed⟩

/-- 时钟分支与已处理的两种概括可以重叠。只索取互斥余项。 -/
def ClockOnly (J : F.Context G) {R : RawModel (E L)} {r : Obj V} {h d : N L}
    (W : DiagramFor J R (entries L r) h d) :=
  ∀ i n σ g, Pending J W i n σ g →
    (∀ k, ¬CA R k (matrixCode R (slot R h i)) (stmt R h i)) →
    Clock R (matrixCode R (slot R h i)) (stmt R h i) → TrueLine (inL V) F.c F.d F.t J.v n.val g

theorem direct_iff (a : Setup J R P h b r flag d W T S c)
    (tr : ∀ Z : Small F, Transfer J W Z.d.val Z.t.val) : Direct J W ↔ ClockOnly J W := by
  refine ⟨fun t i n σ g u _ _ => t i n σ g u,?_⟩
  intro t
  apply direct_of_transfer a tr
  intro i n σ g u y
  by_cases q : ∃ k, CA R k (matrixCode R (slot R h i)) (stmt R h i)
  · obtain ⟨k,l⟩ := q
    exact pending_of_transfer a tr u l
  exact t i n σ g u (fun k z => q ⟨k,z⟩) y
end
end R5CA
