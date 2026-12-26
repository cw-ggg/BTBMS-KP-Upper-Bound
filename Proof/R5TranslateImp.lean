import R5TranslateImpSingle

/-! 同一真实图、常量前缀、译本和末句。末端三行的句法和叶可靠性可独立得到。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5TranslateImp
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA Parse Truth R5AdmissibleModel R5AdmissibleSemantics R5UpperKB
open R5UpperTranslation R5TranslateEnd
open R5TranslatePool (Diagram)
open R5TranslateRows (Inputs ValidAt Shifts Expand Axioms cap rank width)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
  {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)
  [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L))
  {h d : N L} {b : Bool} {c : R5AdmissibleRoot.Checker} (P : Machine.Parts c)
  {T q f : Obj V}

abbrev PoolFor (d e : N L) := Diagram R ((catalogue J).rule (env R d e))

def Tail (m q f : Obj V) := ∃ g t, Gen (inL V) J.n g m q ∧ Imp (inL V) J.n t g f ∧
    Well (inL V) g J.n ∧ Well (inL V) t J.n ∧ TrueLine (inL V) F.c F.d F.t J.v J.n t

/-- 合取中的最后一项把剩余接线限制在本次图、同一个 q、同一张投影表。 -/
theorem terminal (ok : Strict R h) (edges : Edges P h G) :
    ∃ K : F.Context G, Sub (inL V) J.v K.v ∧ K.l=J.l ∧ K.r=J.r ∧ K.R=J.R ∧
      ∃ b d, ∃ Q : PoolFor K R d (R.right (R.right h)), ∃ T q f,
      Q.Reads T ∧ Copy R K h Q.d T Q.I (Atom K) b d q ∧
      Graphs K (tests (R5TruthArithmetic.fuel P) d (R.right (R.right h))) ∧
      Shared K (tests (R5TruthArithmetic.fuel P) d (R.right (R.right h))) ∧
      K.End f ∧ Well (inL V) f K.n ∧ Witness K q f ∧
      R5TranslateRows.Local K (size R K).val q f ∧ Tail K (size R K).val q f ∧
      (∀ extra, Inputs K R h extra Q.d T Q.I (initial K) q → ValidAt K extra →
        ¬∃ X, Mem (inL V) X F.B.D.val ∧ K.Describes X) := by
  obtain ⟨b,d,m,code⟩ := split_head R ok
  obtain ⟨K,sub,l,r,v,_,a,s⟩ := prepare (R5TruthArithmetic.fuel P) d (R.right (R.right h)) J
  obtain ⟨Q,T,q,u,cp⟩ := actual K R ok m code
  obtain ⟨f,e,wf⟩ := K.has_end
  obtain ⟨g,gn⟩ := R5TranslateRows.make_gen L.H.innerCore (successor R K) q
  obtain ⟨t,im⟩ := R5TruthScheme.make_imp L.H.innerCore K.n g f
  have wg := R5TranslateRows.gen_well L.H.innerCore gn K.fin cp.well
  exact ⟨K,sub,l,r,v,b,d,Q,T,q,f,u,cp,a,s,e,wf,(witness_for R K P edges a m cp.tree e).2,
    bridge K R P edges a cp e,⟨g,t,gn,im,wg,imp_build L.H.innerCore im wg wf,
    leaf K R P edges a cp e wf g t gn im⟩,fun _ rows valid => reject K R P ok.1 edges a cp rows valid e wf⟩

/-- 三个固定程序的规格只在恢复同环境功能性时出现。 -/
theorem finish (ok : Check R h) (edges : Edges P h G)
    (a : Graphs J (tests (R5TruthArithmetic.fuel P) d (R.right (R.right h))))
    (s : Shared J (tests (R5TruthArithmetic.fuel P) d (R.right (R.right h))))
    (correct : Correct R (R5TruthArithmetic.fuel P))
    (Q : PoolFor J R d (R.right (R.right h))) (r : Q.Reads T)
    (cp : Copy R J h Q.d T Q.I (Atom J) b d q)
    (shifts : Shifts R h Q.I) (expand : Expand R h (cap R h (width J R)) Q.I)
    {extra : Obj V → Obj V → Prop}
    (ax : Axioms R h (cap R h (width J R)) Q.I (fun n p => J.Leaf n p ∨ extra n p))
    (valid : ValidAt J extra) (e : J.End f) (wf : Well (inL V) f J.n) :
    ¬∃ X, Mem (inL V) X F.B.D.val ∧ J.Describes X :=
  reject J R P ok edges a cp ⟨decoder J R correct s Q r,shifts,expand,ax,cp.ordinary⟩ valid e wf

/-- 原 D 的记录按定义与 B 的记录一致。加强头的实际接受保证了输出方程。 -/
theorem accepted_tail (ok : Accepted L B h) (edges : Edges D h G) :
    ∃ K : F.Context G, Sub (inL V) J.v K.v ∧
      ∃ b d, ∃ Q : PoolFor K R d (R.right (R.right h)), ∃ T q f,
      Q.Reads T ∧ Copy R K h Q.d T Q.I (Atom K) b d q ∧
      Graphs K (dict d (R.right (R.right h))) ∧ K.End f ∧ Well (inL V) f K.n ∧
      Witness K q f ∧ Tail K (size R K).val q f := by
  obtain ⟨K,sub,_,_,_,b,d,Q,T,q,f,r,cp,g,_,e,w,v,_,t,_⟩ :=
    terminal J R D ((R5TranslateEnd.accepted R).mp ok) edges
  exact ⟨K,sub,b,d,Q,T,q,f,r,cp,g,e,w,v,t⟩

/-- 允许把十个末式位置嵌入更大的译码图。其余原行和原叶必须在这张图上给出。 -/
def Ready (P : Machine.Parts c) :=
  ∀ {X : Type} [Nonempty X] {W : Relation X} (A : Layer W), A.ActualScene →
    ∀ j, Accepted A P j → ∀ [LinearOrder (N A)] [_root_.Zero (N A)]
    (r : RawModel (E A)) (s v w : Obj W), GraphOf A (slot r j) s →
      GraphOf A (cells r j) v → GraphOf A (stmt r j) w → Check r j →
    ∀ (F' : R5UpperTruth.Frame A) (G' : A.M), Edges P j G' →
      ∃ K : F'.Context G', ∃ b d pool T I p extra,
        Graphs K (tests (R5TruthArithmetic.fuel P) d (r.right (r.right j))) ∧
        Copy r K j pool T I (Atom K) b d p ∧
        Inputs K r j extra pool T I (initial K) p ∧ ValidAt K extra

theorem heads (checked : ∀ {X : Type} [Nonempty X] {W : Relation X} (A : Layer W)
      [LinearOrder (N A)] [_root_.Zero (N A)] (r : RawModel (E A)) (j : N A),
      Accepted A P j → Check r j) (ready : Ready P) : HeadSound P := by
  intro X _ W A scene j acc
  obtain ⟨ord,z,⟨r⟩⟩ := model A
  have ok := checked A r j acc
  obtain ⟨s,v,w,sl,cl,st⟩ := R5UpperTranslation.graphs A r j
  obtain ⟨F'⟩ := R5UpperTruth.frame A
  obtain ⟨G',eg⟩ := graph_record P A F' j
  obtain ⟨K,_,_,_,_,_,_,_,a,cp,rows,valid⟩ := ready A scene j acc r s v w sl cl st ok F' G' eg
  obtain ⟨_,e,wf⟩ := K.has_end
  rintro ⟨_,m,path⟩
  exact reject K r P ok eg a cp rows valid e wf (K.trace_of_path m path (fun y x => (eg y x).mpr))

theorem internal_B (ready : Ready B) :
    R5AdmissibleRoot.Internal (R5UpperKB.Machine.implementation B) := by
  apply R5UpperKB.internal B
  exact heads B (fun _ _ _ r _ ok => ((R5TranslateEnd.accepted r).mp ok).1) ready

theorem internal_D (ready : Ready D) :
    R5AdmissibleRoot.Internal (R5UpperKB.Machine.implementation D) := by
  apply R5UpperKB.internal D
  exact heads D (fun A _ _ r _ ok => (R5UpperTranslation.accepted A r _).mp ok) ready

end
end R5TranslateImp
