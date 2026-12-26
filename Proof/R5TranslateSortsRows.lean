import R5TranslateSortsHead
import R5TranslateSortsValue
import R5TranslateProgramFinish

/-! 原行上六个固定叶的真值和投影。其余行只需各自分支的证书。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5TranslateSorts
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse
open R5UpperTranslation R5UpperKB R5AdmissibleModel R5AdmissibleSemantics
open R5TranslateSymbols R5TranslateImp R5TranslatePool
open R5TranslateRows (Decoder Axioms ValidAt budget rank Read cap width)
open R5TranslateProgram (I DiagramFor Terminal LeavesAt)
open R5UpperChecker (pr_number pr_sorts pr_logic)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V} [LinearOrder (N L)]
    [_root_.Zero (N L)] {R : RawModel (E L)} {F : R5UpperTruth.Frame L} {G : L.M}
    {J : F.Context G} {A : AtomRule (inL V)} {d e h i n : N L}
    {Q : Diagram R (ruleFor J R A d e)} {T S f q t : Obj V} {σ : Env L}

def Lines (J : F.Context G) {A : AtomRule (inL V)} (Q : Diagram R A) (m f : Obj V) :=
  ∃ n : N L, ∃ p σ, n.val = m ∧ Six R p ∧ I J Q p m σ f

theorem six_true (D : Decoder R Q.d T Q.I) (c : Compatible R J d e) (g : Graphs J (tests fuel d e))
    {p : N L} (s : Six R p) (u : Q.I p n.val σ f) : TrueLine (inL V) F.c F.d F.t J.v n.val f := by
  obtain ⟨p,z,rfl⟩ := s
  rw [←original_code R] at u
  rcases z with a|rfl
  · exact shape_line D c g a u
  exact order_line D c g u

theorem valid (D : Decoder R Q.d T Q.I) (c : Compatible R J d e) (g : Graphs J (tests fuel d e)) :
    ValidAt J (Lines J Q) := by
  rintro _ _ ⟨n,p,σ,rfl,z,u⟩ _
  exact six_true D c g z u.2

def Rest (R : RawModel (E L)) (u : N L) := ¬Six R (R.left u) ∧
  (Run R (leafTest pr_number) u ∨ Other R u ∨ Run R (leafTest pr_logic) u)

theorem split_leaf (v : Tests R h) (m : i < R.S (top R h)) :
    R5UpperTranslation.Leaf R (slot R h i) ↔ Six R (stmt R h i) ∨ Rest R (slot R h i) := by
  unfold R5UpperTranslation.Leaf Rest stmt
  rw [show Run R (leafTest pr_sorts) (slot R h i) ↔ _ from v i m]
  tauto

def Open (J : F.Context G) {A : AtomRule (inL V)} (Q : Diagram R A) (h C : N L)
    (a : Obj V → Obj V → Prop) :=
  ∀ i, i < R.S (top R h) → Rest R (slot R h i) → ∀ (n : N L) σ f,
    budget R C (rank R i 2) n → I J Q (stmt R h i) n.val σ f →
    PropAx (inL V) n.val f ∨ J.Leaf n.val f ∨ a n.val f

theorem assemble {C : N L} {a : Obj V → Obj V → Prop} (v : Tests R h)
    (val : ValidAt J (Lines J Q)) (r : Open J Q h C a) (w : ValidAt J a) :
    Axioms R h C (I J Q) (fun m f => J.Leaf m f ∨ Lines J Q m f ∨ a m f) ∧
    ValidAt J (fun m f => Lines J Q m f ∨ a m f) := by
  constructor
  · intro i m l n σ f b u
    rcases (split_leaf v m).mp l with s|s
    · exact .inr (.inr (.inl ⟨n,_,σ,rfl,s,u⟩))
    exact (r i m s n σ f b u).imp_right fun y => y.imp_right Or.inr
  rintro n f (y|y) wf
  · exact val n f y wf
  exact w n f y wf

theorem leaves_iff (v : Tests R h) (val : ValidAt J (Lines J Q)) :
    LeavesAt J Q h ↔ ∃ a, Open J Q h (cap R h (width J R)) a ∧ ValidAt J a := by
  constructor
  · rintro ⟨a,r,w⟩
    exact ⟨a,fun i m k => r i m ((split_leaf v m).mpr (.inr k)),w⟩
  rintro ⟨a,r,w⟩
  exact ⟨_,assemble v val r w⟩

variable {b : Bool} {W : DiagramFor J R A h d}

/-- 目标准入图与受限投影同时给出，译本对每一个给定的内部双环境唯一。 -/
def Copies (J : F.Context G) {A : AtomRule (inL V)} (Q : Diagram R A) (h : N L) (S : Obj V) :=
  ∀ i, i < R.S (top R h) → Six R (stmt R h i) → ∀ n : N L, Sub (inL V) J.n n.val →
    ∀ X Y σ, Maps L n.val X Y σ → ∃! f,
      I J Q (stmt R h i) n.val σ f ∧ Read R Q.d S (stmt R h i) n f ∧
      Well (inL V) f n.val ∧ Lines J Q n.val f ∧ TrueLine (inL V) F.c F.d F.t J.v n.val f

theorem copies (z : Terminal J R A h b d W T S q t) : Copies J W h S := by
  intro i m s n l X Y σ a
  have syn := ((R5TranslateSymbols.strict R z.accepted).1.step R m).1
  obtain ⟨f,u,y⟩ := z.original.general l a syn
  have v : I J W (stmt R h i) n.val σ f := ⟨l,u⟩
  exact ⟨f,⟨v,(z.decode.read _ _ _).mpr ⟨σ,v⟩,z.decode.well v,⟨n,_,σ,rfl,s,v⟩,
    six_true z.original.decoder z.original.agreed z.original.graphs s u⟩,fun _ k => y _ k.1.2⟩

end
end R5TranslateSorts
