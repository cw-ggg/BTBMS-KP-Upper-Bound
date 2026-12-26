import R5TranslateLogicRen
import R5TranslateLeaves

/-! 原行命中时，在同一个译本上得到七种逻辑叶之一。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5TranslateLogic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation R5TranslatePool
open R5TruthLogic (Logical EqAt Refl Replace Intro Spec)
open R5TranslateRows (Decoder ValidAt)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V} [LinearOrder (N L)]
    [_root_.Zero (N L)] {R : RawModel (E L)} {D : AtomRule (inL V)} {Q : Diagram R D}
    {f base T : Obj V} {σ : Env L} {p q x y n h i : N L} {s : Bool}

theorem eq_read (a : Q.I (eqn R x y) n.val σ f) : EqAt (inL V) n.val f (σ false x) (σ false y) := by
  have e := Q.layout.atom false a (R.left_pair _ _)
  simpa only [EqAt,Bool.false_eq_true,↓reduceIte,eqn,R.left_pair,R.right_pair] using e

variable (one : Single D) (unif : Uniform L D base) (sub : Sub (inL V) base n.val)
    (dec : Decoder R Q.d T Q.I)
include unif sub dec

theorem replace (r : Rename R false x y p q) (a : Q.I (imp R (eqn R x y) (imp R p q)) n.val σ f) :
    Replace (inL V) n.val f := by
  obtain ⟨_,_,e,t,b⟩ := dec.imp a
  obtain ⟨_,_,u,v,c⟩ := dec.imp t
  exact ⟨_,_,_,_,_,_,Q.layout.slots a _ _,Q.layout.slots a _ _,eq_read e,replacement unif sub r u v,c,b⟩

theorem intro_leaf (r : Rename R s x y p q)
    (a : Q.I (imp R q (ex R (R5TranslateRows.tag s) x p)) n.val σ f) : Intro (inL V) n.val f := by
  obtain ⟨_,_,v,t,b⟩ := dec.imp a
  obtain ⟨_,e,u⟩ := dec.bind s t
  have z := R5TranslateRows.succ R n
  exact ⟨_,_,_,_,none,none,_,_,Q.layout.slots a _ _,instance_put unif sub r z u v,trivial,
    ⟨z,_,e,rfl⟩,b,rfl⟩

theorem spec_leaf (r : Rename R s x y p q)
    (a : Q.I (imp R (gen R (R5TranslateRows.tag s) x p) q) n.val σ f) : Spec (inL V) n.val f := by
  obtain ⟨_,_,t,v,b⟩ := dec.imp a
  obtain ⟨_,u,_,_,e,k,z,c⟩ := dec.gen s t
  exact ⟨_,_,_,_,none,none,_,_,Q.layout.slots a _ _,instance_put unif sub r z u v,trivial,
    ⟨_,_,e,⟨z,_,k,rfl⟩,c⟩,b,rfl⟩

include one

theorem logical {u : N L} (hit : Logic R u) (a : Q.I (R.left u) n.val σ f) : Logical (inL V) n.val f := by
  rcases hit with t|z|⟨r,b|b|b⟩|⟨r,b|b⟩
  · exact .inl (taut Q one t a)
  · rw [z] at a
    exact .inr (.inl ⟨_,Q.layout.slots a _ _,eq_read a⟩)
  · rw [b] at a
    exact .inr (.inr (.inl (replace unif sub dec r a)))
  · rw [b] at a
    exact .inr (.inr (.inr (.inl (intro_leaf unif sub dec r a))))
  · rw [b] at a
    exact .inr (.inr (.inr (.inr (.inl (spec_leaf unif sub dec r a)))))
  · rw [b] at a
    exact .inr (.inr (.inr (.inl (intro_leaf unif sub dec r a))))
  rw [b] at a
  exact .inr (.inr (.inr (.inr (.inl (spec_leaf unif sub dec r a)))))

open R5AdmissibleSemantics
open R5UpperChecker (pr_logic)

theorem logic_row (ok : Accepted L B h) (b : i < R.S (top R h))
    (hit : Run R (leafTest pr_logic) (slot R h i)) (a : Q.I (stmt R h i) n.val σ f) :
    Logical (inL V) n.val f := logical one unif sub dec (((line R ok i b).2).mp hit) a

variable {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)

theorem row_true (ok : Accepted L B h) (b : i < R.S (top R h))
    (hit : Run R (leafTest pr_logic) (slot R h i)) (a : Q.I (stmt R h i) n.val σ f) :
    R5TranslateLeaves.extra L F n.val f ∧ TrueLine (inL V) F.c F.d F.t J.v n.val f := by
  have e : R5TranslateLeaves.extra L F n.val f := .inr (.inl (logic_row one unif sub dec ok b hit a))
  exact ⟨e,R5TranslateLeaves.sound L F G J _ _ e (Q.layout.well a)⟩

omit one unif sub dec [LinearOrder (N L)] [_root_.Zero (N L)] in
theorem valid : ValidAt J (Logical (inL V)) := R5TruthLogic.leaf_sound L F G J

end
end R5TranslateLogic
