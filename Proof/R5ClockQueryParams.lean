import R5ClockQuerySlots
import R5TranslateRepresentSpec
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ClockQuery
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB R5TranslateVerified R5TranslateLow
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse Truth
open R5AdmissibleModel R5AdmissibleSemantics
open R5UpperTruth (Frame MemAt EqualTruth Both memAt_iff)
open R5TranslatePool (Diagram AtomRule Maps)
open R5TranslateRows (Decoder succ)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)}
    {F : Frame L} {G : L.M} {J : F.Context G}
    {A : AtomRule (inL V)} {Q : Diagram R A} {Y : Obj V}
    {p q x y d w n b e i : N L} {f g v u : Obj V} {σ τ : Env L}
open R5TranslateRepresent (Prefix)
open BoundedDef
variable {P z : Obj V}

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
/-- 族域本身可能不在内层，但其数对读值恒真。 -/
theorem fam_total (F : Frame L) (x y : N L) : Graph.Entry (inL V) F.fam x.val y.val := by
  obtain ⟨z,m,r⟩ := L.checked_in_L.1.closed.pair _ _ (F.num x).property (F.num y).property
  refine ⟨z,(F.families _).mpr ⟨m,?_⟩,r⟩
  obtain ⟨s,t,u,v,h⟩ := r
  intro i hi
  apply (F.shared _).mpr
  intro j hj
  rcases (h _).mp hi with rfl|rfl
  · rcases (u _).mp hj with rfl|rfl <;> exact x.property
  rcases (v _).mp hj with rfl|rfl
  · exact x.property
  exact y.property

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
theorem full_graph (L : Layer V) : ∃ X : L.M, ∀ x y : N L, Graph.Entry (inL V) X.val x.val y.val := by
  letI : Nonempty L.M := ⟨L.numObj⟩
  obtain ⟨X,e⟩ := L.model.relation L.numObj L.numObj (R:=fun a _ => a=a) (D1.bounded (by kp_form))
  let h := L.H.innerCore.passage L.trans L.numObj.property
  let m := fun i : N L => (⟨i.val,L.trans _ L.numObj.property _ i.property⟩ : L.M)
  exact ⟨X,fun x y => (h.entry X (m x) (m y)).mp ((e _ _).mpr ⟨x.property,y.property,rfl⟩)⟩

structure Params (J : F.Context G) (v n P : Obj V) : Prop where
  small : Val.FunctionTo (inL V) L.c P
  length : Graph.OnDomain (inL V) P n
  keep : ∀ ⦃i X⦄, Graph.Entry (inL V) v i X → Mem (inL V) X L.c → Graph.Entry (inL V) P i X
  pre : Prefix J P

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
theorem params (m : Mem (inL V) v F.d) (s : Sub (inL V) J.v v) (l : Graph.OnDomain (inL V) v n.val) :
    ∃ P, Params J v n.val P := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  obtain ⟨X,all⟩ := full_graph L
  let cond := fun i y => Graph.Entry (inL V) v i y ∨
    (y=X.val ∧ Graph.Entry (inL V) v i F.fam ∧ ¬Mem (inL V) F.fam L.c)
  obtain ⟨g,h⟩ := L.H.class_kp.relation n.val L.c (R:=cond) (D1.bounded (by unfold cond; kp_form))
  obtain ⟨P,c,t⟩ := L.H.class_kp.clean n.val L.c g
  have r (i y : Obj V) : Graph.Entry (inL V) P i y ↔ Mem (inL V) i n.val ∧ Mem (inL V) y L.c ∧ cond i y := by
    rw [t,h]; tauto
  have keep {i y} (e : Graph.Entry (inL V) v i y) (u : Mem (inL V) y L.c) :=
    (r i y).mpr ⟨l.domain e,u,.inl e⟩
  have len : Graph.OnDomain (inL V) P n.val := by
    refine ⟨c,?_⟩
    intro i mi
    obtain ⟨y,ey,_⟩ := l.2 i mi
    by_cases u : Mem (inL V) y L.c
    · refine ⟨y,keep ey u,?_⟩
      intro z ez
      rcases ((r _ _).mp ez).2.2 with a|⟨_,a,b⟩
      · exact l.single a ey
      exact (b (l.single ey a ▸ u)).elim
    obtain rfl := ((F.ad _).mp (R5TranslateAtoms.inside m l ey)).resolve_left u
    refine ⟨X.val,(r _ _).mpr ⟨mi,X.property,.inr ⟨rfl,ey,u⟩⟩,?_⟩
    intro z ez
    obtain ⟨_,mz,d⟩ := (r _ _).mp ez
    rcases d with a|⟨e,_⟩
    · exact (u (l.single a ey ▸ mz)).elim
    exact e
  obtain ⟨_,fin,ll,_⟩ := (F.row.1.1 _).mp m
  obtain rfl := L.H.innerCore.same_length l ll
  refine ⟨P,⟨_,fin,len,fun _ _ e => ((r _ _).mp e).2.1⟩,len,fun _ _ => keep,?_,?_⟩
  · intro j hj
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · exact keep (s.move (domain_entry J 0 (by decide))) L.numObj.property
    exact keep (s.move (domain_entry J 1 (by decide))) F.B.D.property
  intro k _ a b ea eb x y
  rcases ((r _ _).mp ea).2.2 with u|⟨rfl,u,_⟩
  · rw [l.single u (s.move eb)]
  rw [l.single (s.move eb) u]
  exact iff_of_true (all _ _) (fam_total _ _ _)
end
end R5ClockQuery
