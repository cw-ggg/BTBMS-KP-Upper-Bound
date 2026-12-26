import R5TranslateCombinedHead
import R5TranslateMatrixInduction

/-! 仅对命中且尚未关闭的分支索取数值规格。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TranslateCombined
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R5UpperTranslation R5UpperKB R5TranslateVerified
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open R5AdmissibleModel R5TranslateNumber
open R5TranslateSymbols (P)
open R5TranslatePool (entries)
open R5TranslateProgram (DiagramFor)
open R5TranslateLeaves (X Y Body)
open R5TranslateAtoms (Placed)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)}
    {F : R5UpperTruth.Frame L} {G : L.M} {K : F.Context G}
    {h d i b : N L} {r T₀ S q f : Obj V} {flag : Bool} {W : DiagramFor K R (entries L r) h d}

theorem covered (a : Placed K R h b r flag d W T₀ S q f) (m : i<R.S (top R h)) :
    R5TranslateMatrix.Covered K R (R5TranslateSymbols.ruleFor K R (entries L r) d
      (R.right (R.right h))) (Body R (slot R h i)) := by
  intro k y _
  exact a.read _ (a.within i m _ (.inr (.inr (.inr (.inr (.inl rfl))))) k y)

theorem matrix (a : Placed K R h b r flag d W T₀ S q f) (m : i<R.S (top R h))
    (t : Matrix R (Y R (slot R h i)) (Body R (slot R h i))) :
    MatrixRead K W (Y R (slot R h i)) (Body R (slot R h i)) :=
  R5TranslateMatrix.matrix a.terminal.original.decoder (tags _ a.data.graphs a.data.shared R)
    t (covered a m)

structure Numeric (R : RawModel (E L)) (C : Machine.Parts R5UpperChecker.checker) (u : N L) : Prop where
  pair : X R u = R.zero → Linked R (paProg.val R (X R u)) (R.left u) →
    Agrees R C lessIndex ∧ Agrees R C (Raw.runIndex PA.add) ∧ Agrees R C (Raw.runIndex PA.mul)
  raw : ∀ z, z < X R u → X R u = R.S z → Plain R (R.left z) → Plain R (R.right z) →
    Linked R (T.eval R T.sentence z) (R.left u) →
    Agrees R C lessIndex ∧ Agrees R C Raw.zeroIndex ∧ Agrees R C Raw.lookupIndex ∧
    Laws R C (R.left z) (R.right z)
  ind : Linked R (T.eval R T.inductionSchema (R.right u)) (R.left u) → Agrees R C lessIndex
variable {u : N L}

theorem Numeric.local_data (a : Placed K R h b r flag d W T₀ S q f) (m : i<R.S (top R h))
    (v : Numeric R P (slot R h i)) : Local K R (entries L r) h d W (slot R h i) := by
  apply a.routing.local_data a.within a.basic a.data m
  refine ⟨fun z l e c t s => (v.raw z l e c t s).2.2.2,?_⟩
  exact fun x _ => .inl (matrix a m x)

theorem core (l : Agrees R P lessIndex) (z : Agrees R P Raw.zeroIndex) : Core R P := by
  have a := R5TranslateSymbols.faithful R
  refine ⟨a _ (.inl rfl),a _ (.inr (.inl rfl)),?_,?_,l⟩
  · intro x y
    unfold R5TranslateNumber.Agrees Raw.zeroIndex at z
    change graph R P (num R (indexOf .zero)) x y ↔ _
    rw [R5TranslateNumber.graph,graph_num,z]; exact R.zero_graph _ _
  intro x y
  change graph R P (num R (indexOf .succ)) x y ↔ _
  rw [R5TranslateNumber.graph,graph_num]
  exact (R5TranslateSymbols.succ_iff R x y).trans (R.succ_graph _ _)

theorem Numeric.certificate (v : Numeric R P u) (l : Local K R (entries L r) h d W u)
    (a : Placed K R h b r flag d W T₀ S q f) (n : Number R u) : Certificate K W P u := by
  have use := uses (A:=entries L r) R a.data.graphs a.data.shared
  have j := R5TranslateSymbols.faithful R Raw.fstIndex (.inl rfl)
  have k := R5TranslateSymbols.faithful R Raw.sndIndex (.inr (.inl rfl))
  unfold Raw.fstIndex at j
  unfold Raw.sndIndex at k
  apply extract n
  constructor
  · intro x t
    obtain ⟨m,p,q⟩ := v.pair x t
    refine ⟨?_,fun z => (use z _).mpr (l.pair x t z)⟩
    unfold R5TranslateNumber.Agrees at m p q
    simp only [Form.Matches,PA.axiomPair,RawSyntax.pair,RawSyntax.call,RawSyntax.run,RawSyntax.lt,
      Transfer.all',Transfer.arr,liftF,m,p,q,j,k,true_and]
  · intro z m x p q t
    obtain ⟨e,y,o,_⟩ := v.raw z m x p q t
    obtain ⟨law,atoms⟩ := l.raw z m x p q t
    refine ⟨core e y,?_,?_,law,(use z _).mpr atoms⟩
    · have s := R5TranslateSymbols.faithful R Raw.succIndex (.inr (.inr rfl))
      unfold R5TranslateNumber.Agrees at e y
      unfold Raw.succIndex at s
      unfold Raw.zeroIndex at y
      simp only [Form.Matches,RawSyntax.order,RawSyntax.run,RawSyntax.lt,Transfer.all',Transfer.arr,
        Transfer.alt,Transfer.iff',liftF,e,s,y,true_and]
    unfold R5TranslateNumber.Agrees at e o
    unfold Raw.lookupIndex at o
    simp only [Form.Matches,RawSyntax.coding,RawSyntax.pair,RawSyntax.call,RawSyntax.run,RawSyntax.lt,
      Transfer.all',Transfer.arr,liftF,e,o,j,k,true_and]
  · intro t
    have m := v.ind t
    refine ⟨?_,fun z => (use z _).mpr (l.ind t z)⟩
    unfold R5TranslateNumber.Agrees at m
    simp only [Form.Matches,inductionOn,Formula.allSet,Formula.all,Formula.imp,m,true_and]
  exact l.matrix

end
end R5TranslateCombined
