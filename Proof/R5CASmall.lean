import R5TranslateCombinedEval
import R5TranslateLowView
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5CA
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB R5TranslateVerified
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse Truth BoundedDef
open R5AdmissibleModel R5AdmissibleSemantics
open R5UpperTruth (Frame MemAt EqualTruth Both memAt_iff)
open R5TranslatePool (Diagram AtomRule Maps)
open R5TranslateRows (Decoder succ)
open R5TranslateLow
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)}
    {F : Frame L} {G : L.M} {J : F.Context G}
    {A : AtomRule (inL V)} {Q : Diagram R A} {Y : Obj V}
    {p q x y d w n b e i : N L} {f g v u z : Obj V} {σ : Env L}

/-- 保留所有在 M 中的旧参数，对额外值只保留数对的读值。 -/
def Preserves (L : Layer V) (v w : Obj V) :=
  ∀ i x, Graph.Entry (inL V) v i x → ∃ y, Graph.Entry (inL V) w i y ∧
    (Mem (inL V) x L.c → y=x) ∧ ∀ a b : N L,
      Graph.Entry (inL V) x a.val b.val ↔ Graph.Entry (inL V) y a.val b.val

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
theorem all_pairs (F : Frame L) (a b : N L) : Graph.Entry (inL V) F.fam a.val b.val := by
  have mem := fun x : N L => L.trans _ L.numObj.property _ x.property
  obtain ⟨z,m,s,t,h,k,l⟩ := L.checked_in_L.1.closed.pair _ _ (mem a) (mem b)
  refine ⟨z,(F.families _).mpr ⟨m,?_⟩,s,t,h,k,l⟩
  intro r mr
  apply (F.shared _).mpr
  intro y my
  rcases (l _).mp mr with rfl|rfl
  · rcases (h _).mp my with rfl|rfl <;> exact a.property
  rcases (k _).mp my with rfl|rfl
  · exact a.property
  exact b.property

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
theorem project (mv : Mem (inL V) v F.d) (len : Graph.OnDomain (inL V) v n.val) :
    ∃ P : L.M, Graph.OnDomain (inL V) P.val n.val ∧ Preserves L v P.val := by
  letI : Nonempty L.M := ⟨L.numObj⟩
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  let H := L.H.innerCore
  obtain ⟨p,r⟩ := L.model.relation L.numObj L.numObj (R:=fun x y => x=x ∧ y=y)
    (D1.bounded (by kp_form))
  have all (a b : N L) : Graph.Entry (inL V) p.val a.val b.val :=
    ((H.passage L.trans L.numObj.property).entry p (F.num a) (F.num b)).mp
      ((r _ _).mpr ⟨a.property,b.property,rfl,rfl⟩)
  let φ := fun i y => Graph.Entry (inL V) v i y ∨
    (¬Mem (inL V) F.fam L.c ∧ Graph.Entry (inL V) v i F.fam ∧ y=p.val)
  obtain ⟨g,e⟩ := H.kp.relation n.val L.c (R:=φ) (D1.bounded (by unfold φ; kp_form))
  obtain ⟨w,c,rw⟩ := H.kp.clean n.val L.c g
  have ev i y : Graph.Entry (inL V) w i y ↔ Mem (inL V) i n.val ∧ Mem (inL V) y L.c ∧ φ i y := by
    rw [rw,e]; tauto
  obtain ⟨j,fin,ln,ran⟩ := (F.row.1.1 _).mp mv
  obtain rfl := H.same_length len ln
  have keep : Preserves L v w := by
    intro i x hx
    have mi := len.domain hx
    by_cases m : Mem (inL V) x L.c
    · exact ⟨x,(ev i x).mpr ⟨mi,m,.inl hx⟩,fun _ => rfl,fun _ _ => Iff.rfl⟩
    obtain rfl := ((F.ad _).mp (ran _ _ hx)).resolve_left m
    exact ⟨_,(ev _ _).mpr ⟨mi,p.property,.inr ⟨m,hx,rfl⟩⟩,fun t => (m t).elim,
      fun a b => iff_of_true (all_pairs F a b) (all a b)⟩
  have unique {i y z} (hy : Graph.Entry (inL V) w i y) (hz : Graph.Entry (inL V) w i z) : y=z := by
    obtain ⟨_,my,ey⟩ := (ev _ _).mp hy
    obtain ⟨_,mz,ez⟩ := (ev _ _).mp hz
    rcases ey with t|⟨a,t,rfl⟩ <;> rcases ez with s|⟨b,s,rfl⟩
    · exact len.single t s
    · exact (b (len.single t s ▸ my)).elim
    · exact (a (len.single s t ▸ mz)).elim
    rfl
  have lw : Graph.OnDomain (inL V) w n.val := by
    refine ⟨c,?_⟩
    intro i mi
    obtain ⟨x,hx,_⟩ := len.2 _ mi
    obtain ⟨y,hy,_⟩ := keep i x hx
    exact ⟨_,hy,fun _ h => unique h hy⟩
  exact ⟨⟨w,L.finite_parameters ⟨_,fin,lw,fun _ _ h => ((ev _ _).mp h).2.1⟩⟩,lw,keep⟩

structure Small (F : Frame L) where
  a : L.M
  d : L.M
  t : L.M
  trans : Head.Trans (inL V) a.val
  nums : Mem (inL V) L.H.natural a.val
  reals : Mem (inL V) F.B.D.val a.val
  row : RowTest (inL V) a.val d.val t.val
  innerRow : RowTest (inner (inL V) L.c) a d t

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
theorem small_table (mv : Mem (inL V) v F.d) (len : Graph.OnDomain (inL V) v n.val) :
    ∃ (S : Small F) (P : L.M), Mem (inL V) P.val S.d.val ∧
      Graph.OnDomain (inL V) P.val n.val ∧ Preserves L v P.val := by
  letI : Nonempty L.M := ⟨L.numObj⟩
  obtain ⟨P,l,k⟩ := project mv len
  obtain ⟨a,s,_,r,m,t⟩ := (core F.B).ready L.numObj F.B.D P
  let B := L.H.innerCore.passage L.trans L.numObj.property
  have tr : Head.Trans (inL V) a.val := (B.transitive a).mp s.1
  obtain ⟨D,T,u,w⟩ := L.inner_table a
  refine ⟨⟨a,D,T,tr,r,m,w,u⟩,P,(w.1.1 _).mpr ⟨n.val,fun i h => L.H.same_numbers.2 _ h _ n.property,l,?_⟩,l,k⟩
  rintro i y ⟨z,h,b⟩
  exact (coords tr (tr _ t _ h) b).2

end
end R5CA
