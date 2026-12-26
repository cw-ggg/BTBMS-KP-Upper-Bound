import R5UpperTranslationFlat
import R5UpperTranslationAlign

/-! 条件接口。源的行号和位置不必与目标行号相同，允许在不同元数下复制一个源式。
    此处不给出非标准树整表存在性。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5UpperTranslation
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse
open OneY.PairPTO.ACA R5AdmissibleModel R5AdmissibleSemantics R5UpperKB
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V} [LinearOrder (N L)]
    [_root_.Zero (N L)] (R : RawModel (E L)) (h : N L) (P : Tape (Obj V))
    (ax : Obj V → Obj V → Prop)

/-- 每个目标位置可选自己所需的环境。`read` 是同一源式在不同环境下的像，
    只要求当前推理所需的前提可读。 -/
def Site (k n f : Obj V) := ∃ (i : N L) (a : ℕ) (p : N L)
    (read : N L → Obj V → Obj V → Prop),
  Occurs R h i a p ∧ read p n f ∧
  (∀ b m g, read b m g → Well (inL V) g m) ∧
  (∀ b m g, Earlier R h i a b → read b m g →
    ∃ j : N L, Mem (inL V) j.val k ∧ P.At (inL V) L.H.natural j.val m g) ∧
  (Base R h i a p → PropAx (inL V) n f ∨ ax n f) ∧
  (∀ b, Earlier R h i a b → Earlier R h i a (imp R b p) →
    ∃ g t, read b n g ∧ read (imp R b p) n t ∧ Imp (inL V) n t g f) ∧
  (∀ b, Earlier R h i a b → General R b p →
    ∃ m g, read b m g ∧ Gen (inL V) n f m g)

theorem checked (c : Check R h) (len : Mem (inL V) P.length L.H.natural)
    (u : ∀ k n f, P.At (inL V) L.H.natural k n f → Site R h P ax k n f) :
    P.Checked (inL V) L.H.natural ax := by
  refine ⟨len,?_⟩
  intro k n f atK
  obtain ⟨i,a,p,read,e,v,w,r,l,m,g⟩ := u k n f atK
  refine ⟨w _ _ _ v,?_⟩
  have prev {b : N L} {m f : Obj V} (a₀ : Earlier R h i a b) (t : read b m f) :
      P.Prior (inL V) L.H.natural k m f := by
    obtain ⟨j,l,y⟩ := r _ _ _ a₀ t
    exact ⟨j.val,l,y⟩
  rcases flatten R c e with z|⟨q,z,y⟩|⟨q,z,y⟩
  · exact (l z).imp_right Or.inl
  · obtain ⟨b,t,vb,vt,o⟩ := m q z y
    exact .inr (.inr (.inl ⟨b,t,prev z vb,prev y vt,o⟩))
  obtain ⟨d,b,k,hb⟩ := g q z y
  exact .inr (.inr (.inr ⟨d,b,prev z k,hb⟩))

/-- 明列剩下的构造要求。`endAt` 需把给定末句的译本写入目标行。
    源表、真实边图、前缀和末句的选择都在构造之前。 -/
theorem translate (extra : Leaves)
    (place : ∀ {X : Type} [Nonempty X] {W : Relation X} (A : Layer W), A.ActualScene →
      ∀ (h : N A) (_ : LinearOrder (N A)) (_ : _root_.Zero (N A)) (r : RawModel (E A))
        (u v w : Obj W), GraphOf A (slot r h) u → GraphOf A (cells r h) v →
        GraphOf A (stmt r h) w → Check r h →
      ∀ (F : R5UpperTruth.Frame A) (G : A.M),
        (∀ y x : N A, Graph.Entry (inL W) G.val y.val x.val ↔ ∃ t, Record A D h y x t) →
      ∀ (J : F.Context G) (f : Obj W), J.End f → Well (inL W) f J.n →
        Occurs r h (top r h) 2 (lastProg.val r (r.right h)) →
        ∃ (P : Tape (Obj W)) (k : N A), Mem (inL W) P.length A.H.natural ∧
          P.At (inL W) A.H.natural k.val J.n f ∧
          ∀ i n b, P.At (inL W) A.H.natural i n b →
            Site r h P (fun m q => J.Leaf m q ∨ extra A F m q) i n b) : Translate D extra := by
  intro X _ W A scene j ok F G eq J
  obtain ⟨l,z,r,u,v,w,x,y,b,c,_,_⟩ := decode A ok
  obtain ⟨f,e,hf⟩ := J.has_end
  obtain ⟨T,k,len,endAt,s⟩ := place A scene j l z r u v w x y b c F G eq J f e hf (final_occurs r c)
  exact ⟨T,k.val,f,checked r j T _ c len s,endAt,e⟩

theorem internal {extra : Leaves} (leaf : LeafSound extra) (tr : Translate D extra) :
    R5AdmissibleRoot.Internal (Machine.implementation D) := internal_of_tapes D leaf tr

theorem bound {extra : Leaves} (leaf : LeafSound extra) (tr : Translate D extra)
    (p : R5AdmissibleDomain.PerSeed) :
    R5AdmissibleDomain.B p.globalWO < Bare.pto R5AdmissibleModel.Syntax.D₁Named :=
  R5UpperKB.bound D R5UpperChecker.proofs leaf tr p

end
end R5UpperTranslation
