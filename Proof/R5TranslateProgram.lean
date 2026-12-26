import R5TranslateProgramLeaves

/-! 用原 P 的实际燃料，附加激活的消去位置和算术行检验。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5TranslateProgram
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB R5TranslateEnd R5TranslateImp R5TranslatePool
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse
open R5AdmissibleModel R5AdmissibleSemantics
open R5TranslateSymbols (P fuel ruleFor)
open R5TranslateVerified (Tests leaves)
open R5UpperChecker (checker)
open R5TranslateRows (Shifts Expand Read)
open R5TranslateExpand (Selected needed_selected)
open R5UpperKB.Machine (implementation Parts)
noncomputable section

abbrev program : Parts checker := stack leaves

theorem standard (h : ℕ) : Machine.Pass RawModel.standardModel program h ↔
    checker.verify (R5UpperChecker.tag h) (R5UpperChecker.val h) :=
  R5TranslateVerified.pass_standard program h

variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L)) {h : N L}

theorem checks (h : N L) : Accepted L program h ↔ Strict R h ∧ Selected R h ∧ Tests R h :=
  (stack_accepted leaves R h).trans (and_congr_left' (R5TranslateEnd.accepted R))

theorem records (h x y t : N L) :
    (Machine.Cert R program h x y t ↔ Record L P h x y t) ∧
    (Record L program h x y t ↔ Record L P h x y t) :=
  ⟨R5TranslateSymbols.cert_iff R x y t,(keeps_stack leaves).record h x y t⟩

theorem fixed : Correct R (R5TruthArithmetic.fuel program) ∧
    E L (indexOf (implementation program).index) = Machine.Cmp R program :=
  ⟨R5TranslateSymbols.correct_P R,Machine.same program R⟩

/-- 从通过头出发。G 的每条数域边按实际证书读取，之后所有公式和语义共用 K。 -/
theorem actual (F : R5UpperTruth.Frame L) (ok : Accepted L program h) :
    ∃ G : L.M, Edges P h G ∧ (∀ x y : N L, Graph.Entry (inL V) G.val x.val y.val ↔
      ∃ t, Machine.Cert R program h x y t) ∧
    ∀ J : F.Context G, ∃ K : F.Context G, Sub (inL V) J.v K.v ∧
      K.l=J.l ∧ K.r=J.r ∧ K.R=J.R ∧ (∀ i, i<8 → K.σ i=J.σ i) ∧
    ∃ b d, Data K R program h b d ∧ ∀ A : AtomRule (inL V), Single A → Supplies A K.n L →
      ∃ W : DiagramFor K R A h d, ∃ T S q f, Terminal K R A h b d W T S q f ∧
      (∀ C, Expand R h C (I K W)) ∧
      (∀ i a p, Occurs R h i a p → ∀ n : N L, Sub (inL V) K.n n.val → ∀ X Y σ, Maps L n.val X Y σ →
        ∃! g, I K W p n.val σ g ∧ Well (inL V) g n.val ∧ Read R W.d T p n g ∧ Read R W.d S p n g) ∧
      (Shifts R h (I K W) → OtherLeaves K W h → ¬∃ X, Mem (inL V) X F.B.D.val ∧ K.Describes X) := by
  obtain ⟨G,eg⟩ := graph_record P L F h
  obtain ⟨check,active,tests⟩ := (checks R h).mp ok
  have need := needed_selected R active
  have accepted := (keeps_stack leaves).head L h ok
  refine ⟨G,eg,fun x y => (eg x y).trans (exists_congr fun t => (records R h x y t).1.symm),?_⟩
  intro J
  obtain ⟨K,sub,l,r,g,p,b,d,n,t,c,y,z,build⟩ := terminal J R accepted eg
  refine ⟨K,sub,l,r,g,p,b,d,⟨L.actual_scene,ok,accepted,eg,n,t,c,y,z⟩,?_⟩
  intro A one all
  obtain ⟨W,T,S,q,f,u⟩ := build A one all
  have v (C) : Expand R h C (I K W) := R5TranslateExpand.expand W u.original.all check.1 need
  exact ⟨W,T,S,q,f,u,v,fun _ _ _ o _ m _ _ _ a => u.occurrence need o m a,
    fun sh ax => u.reject ⟨sh,v _,(leaves_iff K W tests u.original.one).mpr ax⟩⟩

def Residual := ∀ {X : Type} [Nonempty X] {Y : Relation X} {M : Layer Y}
    {F' : R5UpperTruth.Frame M} {G' : M.M} (K : F'.Context G')
    [LinearOrder (N M)] [_root_.Zero (N M)] (r : RawModel (E M)) (j : N M) (b : Bool) (k : N M),
    Data K r program j b k → ∃ A : AtomRule (inL Y), Single A ∧ Supplies A K.n M ∧
    ∀ W : DiagramFor K r A j k, Shifts r j (I K W) ∧ OtherLeaves K W j

theorem reduced_iff : Reduced program ↔ Residual := by
  have eq {X : Type} [Nonempty X] {Y : Relation X} {M : Layer Y}
      {F' : R5UpperTruth.Frame M} {G' : M.M} (K : F'.Context G')
      [LinearOrder (N M)] [_root_.Zero (N M)] (r : RawModel (E M)) (j : N M) (b : Bool) (k : N M)
      (v : Data K r program j b k) (A : AtomRule (inL Y)) (one : Single A)
      (W : DiagramFor K r A j k) : LeavesAt K W j ↔ OtherLeaves K W j := by
    have c := R5TranslateSymbols.compatible r K (R5TranslateSymbols.faithful r) v.shared
    exact leaves_iff K W ((checks r j).mp v.accepted).2.2 (R5TranslateSymbols.oneFor K r A one c)
  constructor <;> intro a _ _ _ _ _ _ K _ _ r j b k v <;>
    obtain ⟨A,o,y,u⟩ := a K r j b k v <;> refine ⟨A,o,y,fun W => ⟨(u W).1,?_⟩⟩
  · exact (eq K r j b k v A o W).mp (u W).2
  exact (eq K r j b k v A o W).mpr (u W).2

theorem checked_internal (u : Residual) : R5AdmissibleRoot.Internal (implementation program) :=
  stack_internal leaves (reduced_iff.mpr u)

theorem checked_bound (u : Residual) (p : R5AdmissibleDomain.PerSeed) :
    R5AdmissibleDomain.B p.globalWO < Bare.pto Syntax.D₁Named := stack_bound leaves (reduced_iff.mpr u) p

theorem checked_upper (u : Residual) (p : R5AdmissibleDomain.PerSeed) :
    R5AdmissibleDomain.B p.globalWO < Bare.pto R5UpperEnumeration.UNamed :=
  stack_upper leaves (reduced_iff.mpr u) p

end
end R5TranslateProgram
