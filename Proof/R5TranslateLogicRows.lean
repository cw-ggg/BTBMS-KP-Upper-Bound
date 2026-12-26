import R5TranslateLogicLeaves
import R5TranslateExpandDomain

/-! 保留同一投影中的全体合法赋值。优先识别逻辑叶，重叠行无需重证。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5TranslateLogic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation R5TranslatePool R5AdmissibleSemantics
open R5TruthLogic (Logical)
open R5TranslateRows (Decoder ValidAt Axioms budget rank)
open R5TranslateExpand (admitted)
open R5UpperChecker (pr_logic pr_number pr_sorts)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)

def Room (n f : Obj V) := Sub (inL V) J.n n → Logical (inL V) n f

theorem valid_room : ValidAt J (Room J) := by
  intro n f h w v mv sv a
  have dom := (fits_iff F.row mv).mp a
  have sub : Sub (inL V) J.n n := by
    intro i u
    obtain ⟨x,r,_⟩ := J.len.2 i u
    exact dom.domain (sv.move r)
  exact valid J _ _ (h sub) w v mv sv a

theorem valid_union {A C} (a : ValidAt J A) (b : ValidAt J C) :
    ValidAt J (fun n f => A n f ∨ C n f) := fun n f h => h.elim (a n f) (b n f)

variable [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)} {D : AtomRule (inL V)}
    {Q : Diagram R D} {T : Obj V} {h C : N L} {A : Obj V → Obj V → Prop}

def Other (R : RawModel (E L)) (h C : N L) (Q : Diagram R D) (A : Obj V → Obj V → Prop) :=
  ∀ i, i < R.S (top R h) → ¬Run R (leafTest pr_logic) (slot R h i) →
  (Run R (leafTest pr_number) (slot R h i) ∨ Run R (leafTest pr_sorts) (slot R h i)) →
    ∀ (n : N L) σ f, budget R C (rank R i 2) n → Sub (inL V) J.n n.val → Q.I (stmt R h i) n.val σ f →
      PropAx (inL V) n.val f ∨ J.Leaf n.val f ∨ A n.val f

theorem axioms (ok : Accepted L B h) (one : Single D) (unif : Uniform L D J.n)
    (dec : Decoder R Q.d T Q.I) (other : Other J R h C Q A) :
    Axioms R h C (admitted Q J.n) (fun n f => J.Leaf n f ∨ Logical (inL V) n f ∨ A n f) := by
  rintro i m l n σ f b ⟨sub,u⟩
  by_cases e : Run R (leafTest pr_logic) (slot R h i)
  · exact .inr (.inr (.inl (logic_row one unif sub dec ok m e u)))
  have a := other i m e (l.imp_right (fun t => t.resolve_right e)) n σ f b sub u
  exact a.imp_right (fun z => z.imp_right Or.inr)

theorem all_axioms (ok : Accepted L B h) (one : Single D) (unif : Uniform L D J.n)
    (dec : Decoder R Q.d T Q.I) (other : Other J R h C Q A) :
    Axioms R h C Q.I (fun n f => J.Leaf n f ∨ Room J n f ∨ A n f) := by
  intro i m l n σ f b u
  by_cases s : Sub (inL V) J.n n.val
  · have a := axioms J ok one unif dec other i m l n σ f b ⟨s,u⟩
    exact a.imp_right fun z => z.imp_right fun t => t.imp_left fun r _ => r
  exact .inr (.inr (.inl (fun c => (s c).elim)))

end
end R5TranslateLogic
