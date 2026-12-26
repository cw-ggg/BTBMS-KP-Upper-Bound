import R5TranslateProgramStack
import R5TranslateLogicTaut

/-! 在原槽上用加强头给出的算术判据。命题表和等词自反在同一图上直接消去。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5TranslateProgram
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB R5TranslateEnd R5TranslateImp R5TranslatePool
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse
open R5AdmissibleModel R5AdmissibleSemantics
open R5TranslateSymbols (P fuel ruleFor)
open R5TranslateVerified (Extra Tests Number leaves)
open R5UpperChecker (checker pr_logic pr_sorts)
open R5TranslateRows (Shifts budget rank width cap ValidAt)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)
    [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)}
    {D : AtomRule (inL V)} (Q : Diagram R D) {h : N L}

theorem self_eq {i : N L} {n f : Obj V} {σ : Env L} (u : Q.I (Eql R i i) n σ f) :
    J.Leaf n f := by
  obtain ⟨_,_,_,v,y⟩ := u
  have z := (Q.branch y).1 (congrArg Subtype.val (R.left_pair _ _))
  simp only [Eql,R.right_pair,R.left_pair] at z
  obtain ⟨k,e,p⟩ := Q.atom v.fin v.fst v.fst z
  exact .inl ⟨_,k,v.fst.slot i,e,p⟩

def OpenLeaf (R : RawModel (E L)) (h i : N L) :=
  ¬R5TranslateLogic.Table R (stmt R h i) ∧ (¬∃ x, stmt R h i = Eql R x x) ∧
  (Number R (slot R h i) ∨ Run R (leafTest pr_sorts) (slot R h i) ∨ Run R (leafTest pr_logic) (slot R h i))

def OtherLeaves (h : N L) := ∃ extra, ValidAt J extra ∧
  ∀ i, i < R.S (top R h) → OpenLeaf R h i → ∀ (n : N L) σ f,
    budget R (cap R h (width J R)) (rank R i 2) n → I J Q (stmt R h i) n.val σ f →
      PropAx (inL V) n.val f ∨ J.Leaf n.val f ∨ extra n.val f

theorem leaves_iff (a : Tests R h) (one : Single D) : LeavesAt J Q h ↔ OtherLeaves J Q h := by
  constructor
  · rintro ⟨e,l,v⟩
    exact ⟨e,v,fun i m y => l i m (y.2.2.imp_left (a i m).mpr)⟩
  rintro ⟨e,v,l⟩
  refine ⟨fun n f => e n f ∨ R5TruthLogic.Taut (inL V) n f,?_,?_⟩
  · intro i m leaf n σ f b u
    by_cases t : R5TranslateLogic.Table R (stmt R h i)
    · exact .inr (.inr (.inr (R5TranslateLogic.taut Q one t u.2)))
    by_cases eq : ∃ x, stmt R h i = Eql R x x
    · obtain ⟨_,z⟩ := eq
      rw [z] at u
      exact .inr (.inl (self_eq J Q u.2))
    exact (l i m ⟨t,eq,leaf.imp_left (a i m).mp⟩ n σ f b u).imp_right fun s => s.imp_right Or.inl
  rintro n f (y|y) wf
  · exact v n f y wf
  letI : Nonempty (Obj V) := ⟨J.v⟩
  exact R5TruthLogic.taut_sound L.H.innerCore F.row y

end
end R5TranslateProgram
