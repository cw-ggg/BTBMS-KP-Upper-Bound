import R5TruthSchemeBind
import R5TruthLogic
import R5TruthLogicDiagram

/-! 插槽证书的反图可给消去分配式所需的改名。在根元数之后插槽时，
    旧槽原样保留，量词新增的槽在两侧同步。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5UpperTranslation
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef
open Parse R5AdmissibleSemantics R5TruthScheme
variable {U : Type} [Nonempty U] {V : Relation U} (H : Core V) {h i j k n m f g p q t : U}
include H

theorem slot_injective (fin : FiniteOrd V h) (a : Slot V h i j) (b : Slot V h k j) : i=k := by
  have trans := H.ord.2 _ (fin _ H.least.1)
  rcases a with ⟨u,rfl⟩|⟨u,l⟩ <;> rcases b with ⟨v,rfl⟩|⟨v,r⟩
  · rfl
  · exact (v (trans _ u _ ((r _).mpr (.inr rfl)))).elim
  · exact (u (trans _ v _ ((l _).mpr (.inr rfl)))).elim
  exact H.kp.same_pred l r

/-- `Shift` 的方向在两套接口中相反，反图是有界可定义关系。 -/
theorem shift_ren (wf : Well V f n) (wg : Well V g m) (s : Shift V n f g) :
    R5TruthLogic.Shift V n m g f := by
  obtain ⟨b,r,l,e⟩ := s
  apply R5TruthLogic.Ren.of_alignment H wg wf
    (P:=fun x y => Link V b r y x) (S:=fun i j => Slot V n j i)
    (D1.bounded (by unfold Link; kp_form)) (D1.bounded (by unfold Slot; kp_form)) l
  · intro i j _ mj a
    exact (R5TruthScheme.unique H a (.inl ⟨mj,rfl⟩))
  intro a c x y wa wc u
  obtain ⟨y',x',z,w,d⟩ := e _ _ u
  obtain rfl := ar_eq (ar wc) z
  obtain rfl := ar_eq (ar wa) w
  cases d with
  | atom t na nb pa pb _ _ _ _ i j =>
    exact .inl ⟨_,_,_,_,_,_,pb,pa,i,j,by cases t; exact .inl ⟨nb,na⟩; exact .inr ⟨nb,na⟩⟩
  | neg na nb k _ _ => exact .inr (.inl ⟨_,_,nb,na,k⟩)
  | conj na nb pa pb i j _ _ _ _ => exact .inr (.inr (.inl ⟨_,_,_,_,_,_,nb,na,pb,pa,i,j⟩))
  | ex na nb _ _ eq k _ _ =>
    refine .inr (.inr (.inr ⟨_,_,nb,na,k,?_⟩))
    rintro a b (ma|rfl) (mb|rfl) u
    · exact .inl ⟨ma,mb⟩
    · exact .inr ⟨R5TruthScheme.unique H u eq,rfl⟩
    · exact .inr ⟨rfl,slot_injective H wf.root.1 u eq⟩
    exact .inr ⟨rfl,rfl⟩

/-- 在已有的三个矩阵码上直接生成无守卫的分配叶。产生的全称式可接 `Tape.Gen`。 -/
theorem make_dist (s : Check.Succ V n m) (wp : Well V p m) (wq : Well V q n)
    (wt : Well V t m) (sh : Shift V n q t) :
    ∃ z g e r f, Imp V m z p t ∧ Gen V n g m z ∧ Node V e n 4 p ∧
      Imp V n r e q ∧ Imp V n f g r ∧ R5TruthLogic.Law V n f ∧
      Well V z m ∧ Well V g n ∧ Well V r n ∧ Well V f n := by
  obtain ⟨z,hz⟩ := make_imp H m p t
  obtain ⟨v,hv⟩ := kp_node_exists H m 2 z
  obtain ⟨u,hu⟩ := kp_node_exists H n 4 v
  obtain ⟨g,hg⟩ := kp_node_exists H n 2 u
  obtain ⟨e,he⟩ := kp_node_exists H n 4 p
  obtain ⟨r,hr⟩ := make_imp H n e q
  obtain ⟨f,hf⟩ := make_imp H n g r
  have a : R5TruthLogic.All V n m none g z := ⟨u,v,hg,⟨s,v,hu,rfl⟩,hv⟩
  have b : R5TruthLogic.Ex V n m none e p := ⟨s,p,he,rfl⟩
  have wz := imp_build H hz wp wt
  have wg := a.well H wq.root.1 wz
  have wr := imp_build H hr (b.well H wq.root.1 wp) wq
  exact ⟨z,g,e,r,f,hz,⟨u,v,hg,hu,s,hv⟩,he,hr,hf,
    ⟨m,p,q,t,none,e,z,g,r,wp,shift_ren H wq wt sh,hz,a,b,hr,hf⟩,wz,wg,wr,imp_build H hf wg wr⟩

end R5UpperTranslation
