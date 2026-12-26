import R5UpperKB
import R5UpperTruthRecord

/-! 对相同燃料程序和相同头使用实际满足表。剩余条件只谈证明带翻译和叶。 -/
set_option autoImplicit false
namespace R5UpperKB
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA R5AdmissibleModel R5AdmissibleRoot Machine R5AdmissibleSemantics
noncomputable section
variable {c : Checker} (D : Parts c) {U : Type} [Nonempty U] {V : Relation U} (L : Layer V)

/-- 这里的证书按定义就是解释端的 Cert。边图在 M 中取得。 -/
theorem graph_record (A : R5UpperTruth.Frame L) (h : N L) :
    ∃ G : L.M, ∀ y x : N L, Graph.Entry (inL V) G.val y.val x.val ↔ ∃ t, Record L D h y x t :=
  A.graph_cert (indexOf D.fuel.code) h

abbrev Leaves := ∀ {X : Type} [Nonempty X] {W : Relation X} (A : Layer W),
  R5UpperTruth.Frame A → Obj W → Obj W → Prop

/-- 扩展叶类不取决于特定降列、当前证明头或该头的末句。 -/
def LeafSound (extra : Leaves) := ∀ {X : Type} [Nonempty X] {W : Relation X} (A : Layer W)
    (F : R5UpperTruth.Frame A) (G : A.M) (J : F.Context G) n f,
    extra A F n f → Parse.Well (inL W) f n → TrueLine (inL W) F.c F.d F.t J.v n f

def Translate (extra : Leaves) := ∀ {X : Type} [Nonempty X] {W : Relation X} (A : Layer W),
  A.ActualScene → ∀ h, Accepted A D h → ∀ (F : R5UpperTruth.Frame A) (G : A.M),
    (∀ y x : N A, Graph.Entry (inL W) G.val y.val x.val ↔ ∃ t, Record A D h y x t) →
    ∀ J : F.Context G, ∃ P : Tape (Obj W), ∃ i f,
      P.Checked (inL W) A.H.natural (fun n q => J.Leaf n q ∨ extra A F n q) ∧
      P.At (inL W) A.H.natural i J.n f ∧ J.End f

variable {extra : Leaves}

theorem heads (leaf : LeafSound extra) (tr : Translate D extra) : HeadSound D := by
  intro X _ W A scene h ok
  obtain ⟨F⟩ := R5UpperTruth.frame A
  obtain ⟨G,eq⟩ := graph_record D A F h
  obtain ⟨J⟩ := F.context G
  obtain ⟨P,i,f,p,u,v⟩ := tr A scene h ok F G eq J
  rintro ⟨X,r,path⟩
  exact J.reject p (leaf A F G J) u v (J.trace_of_path r path (fun y x => (eq y x).mpr))

theorem internal_of_tapes (leaf : LeafSound extra) (tr : Translate D extra) :
    Internal (implementation D) := internal D (heads D leaf tr)

theorem bound (pr : Proofs c R5AdmissibleDomain.S) (leaf : LeafSound extra)
    (tr : Translate D extra) (p : R5AdmissibleDomain.PerSeed) :
    R5AdmissibleDomain.B p.globalWO < Bare.pto Syntax.D₁Named :=
  ordinary_strict (implementation D) pr (internal_of_tapes D leaf tr) p

end
end R5UpperKB
