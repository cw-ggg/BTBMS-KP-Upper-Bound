import R5TranslateRecGuard
import R5TruthArithmeticEnd

/-! 递归叶在实际前缀验算。末句可更换前缀，边图和满足表始终不变。 -/
set_option autoImplicit false
namespace R5TranslateRec
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef Parse Truth
open R5AdmissibleModel R5AdmissibleSemantics R5UpperTruth R5TruthScheme
noncomputable section
variable {U : Type} {V : Relation U} {n f : U} {ax : U → U → Prop}

/-- 由任一已识别的良构叶构造单行内部证明。两个坐标图都只有一项。 -/
theorem one (H : Core V) (wf : Well V f n) (leaf : ax n f) :
    ∃ P : Tape U, ∃ i, P.Checked V H.omega ax ∧ P.At V H.omega i n f := by
  obtain ⟨i,mi,_⟩ := H.least.1.1
  obtain ⟨k,mk,s⟩ := H.least.1.2 _ mi
  obtain ⟨p,pair⟩ := kp_pair H i n
  obtain ⟨q,code⟩ := kp_pair H i f
  obtain ⟨a,ar⟩ := singleton H p
  obtain ⟨b,bs⟩ := singleton H q
  obtain ⟨d,ds⟩ := singleton H f
  refine ⟨⟨d,a,b,k⟩,i,⟨mk,?_⟩,self_slot s,wf.root.1 _ H.least.1,(ds _).mpr rfl,
    ⟨p,(ar _).mpr rfl,pair⟩,⟨q,(bs _).mpr rfl,code⟩⟩
  rintro j m g ⟨_,_,mg,⟨z,mz,h⟩,_⟩
  obtain rfl := (ds _).mp mg
  obtain rfl := (ar _).mp mz
  obtain ⟨rfl,rfl⟩ := pair.injective h
  exact ⟨wf,.inr (.inl leaf)⟩

variable [Nonempty U] {L : Layer V} {A : Frame L} {G : L.M} (J : A.Context G)
    {D : Display A} {f : Obj V}

theorem checked_rec (inst : RecAt A J.v J.n f) (wf : Well (inL V) f J.n) :
    ∃ P : Tape (Obj V), ∃ i, P.Checked (inL V) L.H.natural (localLeaves J) ∧
      P.At (inL V) L.H.natural i J.n f :=
  one L.H.innerCore wf (ax:=localLeaves J) (.inr (.inr ((line_iff J).mpr inst)))

/-- 两个 Context 的数值投影图在非数上可以不同，实数见证只读取数上的坐标。 -/
theorem describes_iff (K : A.Context G) {X : Obj V} (m : Mem (inL V) X A.B.D.val) :
    J.Describes X ↔ K.Describes X := by
  have same (i x : Obj V) (mi : Mem (inL V) i L.H.natural) (mx : Mem (inL V) x L.H.natural) :
      Digit (inL V) J.l.val J.r.val X i x ↔ Digit (inL V) K.l.val K.r.val X i x :=
    (J.at_digit ((A.shared _).mp m) ⟨i,mi⟩ ⟨x,mx⟩).symm.trans
      (K.at_digit ((A.shared _).mp m) ⟨i,mi⟩ ⟨x,mx⟩)
  unfold Frame.Context.Describes Trace
  refine forall_congr' fun i => imp_congr_right fun mi => exists_congr fun x =>
    and_congr_right fun mx => and_congr (same i x mi mx) (and_congr ?_ ?_)
  · exact forall_congr' fun y => imp_congr_right fun my => imp_congr (same i y mi my) Iff.rfl
  exact exists_congr fun j => and_congr_right fun mj => exists_congr fun y =>
    and_congr_right fun my => and_congr Iff.rfl (and_congr (same j y mj my) Iff.rfl)

theorem end_iff (K : A.Context G) {g : Obj V} (e : J.End f) (b : K.End g) :
    Graph.Entry (inL V) A.t f J.v ↔ Graph.Entry (inL V) A.t g K.v := by
  rw [R5TruthArithmetic.end_iff A J e,R5TruthArithmetic.end_iff A K b]
  exact not_congr (exists_congr fun _ => and_congr_right fun m => describes_iff J K m)

/-- 额外的统一叶类仍使用原来的量词。递归叶只交给当前前缀。 -/
def Local (extra : R5UpperKB.Leaves) (n f : Obj V) :=
  localLeaves J n f ∨ Guarded J n f ∨ extra L A n f

variable {extra : R5UpperKB.Leaves}

theorem local_sound (valid : R5UpperKB.LeafSound extra) {n : Obj V}
    (h : Local J extra n f) (wf : Well (inL V) f n) :
    TrueLine (inL V) A.c A.d A.t J.v n f := by
  rcases h with (base|ind|recL)|guard|global
  · exact J.leaf base wf
  · exact leaf_sound L A G J n f ind wf
  · exact rec_true J recL
  · exact guarded_sound J guard
  exact valid L A G J n f global wf

/-- 工作前缀允许与目标不同。只记录表的句法检查和指定末行。 -/
def Finished (extra : R5UpperKB.Leaves) := ∃ P : Tape (Obj V), ∃ i g,
  P.Checked (inL V) L.H.natural (Local J extra) ∧
  P.At (inL V) L.H.natural i J.n g ∧ J.End g

/-- 只准换同一框架、同一 G 上的末句。内层表不再含这条换前缀规则。 -/
def Rebase (extra : R5UpperKB.Leaves) (n f : Obj V) :=
  n=J.n ∧ J.End f ∧ ∃ K : A.Context G, Finished K extra

theorem rebase_sound (valid : R5UpperKB.LeafSound extra) {n : Obj V}
    (h : Rebase J extra n f) : TrueLine (inL V) A.c A.d A.t J.v n f := by
  letI : Nonempty (Obj V) := ⟨J.v⟩
  obtain ⟨rfl,e,K,P,i,g,c,atI,b⟩ := h
  intro v mv sub fit
  rw [rigid J sub ((fits_iff A.row mv).mp fit),end_iff J K e b]
  exact R5AdmissibleSemantics.sound L.H.innerCore A.row c
    (fun _ _ => local_sound K valid) atI K.v K.mv (fun _ m => m) ((fits_iff A.row K.mv).mpr K.len)

/-- 给定目标句码也可以使用这条派生规则，不需改变目标元数。 -/
theorem rebase (K : A.Context G) (p : Finished K extra) (e : J.End f) (w : Well (inL V) f J.n) :
    ∃ P : Tape (Obj V), ∃ i, P.Checked (inL V) L.H.natural
      (fun m q => J.Leaf m q ∨ Rebase J extra m q) ∧ P.At (inL V) L.H.natural i J.n f :=
  one L.H.innerCore w (ax:=fun m q => J.Leaf m q ∨ Rebase J extra m q) (.inr ⟨rfl,e,K,p⟩)

end
end R5TranslateRec
