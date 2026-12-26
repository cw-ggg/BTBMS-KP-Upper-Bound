import R5TruthLogicQuant

/-! 内部树的恒等改名，以及带守卫的量词实例所用的原子代换。 -/
set_option autoImplicit false
namespace R5TruthLogic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second BoundedDef Parse Truth R5AdmissibleSemantics
variable {U : Type} {V : Relation U} {n m f g i j k l u v : U}
variable [Nonempty U] (H : Core V)
include H

theorem Ren.identity (h : Well V f n) : Ren V n n f f (· = ·) := by
  obtain ⟨ar,d,mf,tr⟩ := h
  obtain ⟨e,t⟩ := H.kp.union d
  obtain ⟨y,t'⟩ := H.kp.union e
  obtain ⟨b,hb⟩ := H.kp.merge d y
  obtain ⟨r,hr⟩ := H.kp.relation d d (R:=(· = ·)) (D1.bounded (by kp_form))
  obtain ⟨s,hs⟩ := H.kp.relation H.omega H.omega (R:=(· = ·)) (D1.bounded (by kp_form))
  have child {x a} (c : Child V d a x) : Link V b r a a x x := by
    obtain ⟨mx,u,p⟩ := c
    obtain ⟨w,l,k⟩ := p.coords.mpr (.inr rfl)
    have mu := (hb u).mpr (.inr ((t' u).mpr ⟨w,(t w).mpr ⟨x,mx,l⟩,k⟩))
    exact ⟨(hb x).mpr (.inl mx),(hr _ _).mpr ⟨mx,mx,rfl⟩,⟨u,mu,p⟩,⟨u,mu,p⟩⟩
  refine ⟨b,r,s,?_,child ⟨mf,ar⟩,fun _ _ h => ((hs _ _).mp h.2.2).2.2⟩
  rintro a a' x x' ⟨_,o,⟨_,_,p⟩,⟨_,_,q⟩⟩
  obtain ⟨mx,_,rfl⟩ := (hr _ _).mp o
  obtain rfl := q.fst p
  have wx := Child.well (show Child V d a x from ⟨mx,_,p⟩) tr
  refine ⟨wx,wx,?_⟩
  obtain ⟨a',z,fin,sh⟩ := tr _ mx
  obtain ⟨_,key⟩ := sh.arity
  obtain rfl := key.fst p
  have slot {j} (mj : Mem V j a) : Slot V s a a j j := by
    have l := H.ord.1 _ (fin _ H.least.1) _ mj
    exact ⟨mj,mj,(hs _ _).mpr ⟨l,l,rfl⟩⟩
  rcases sh with ⟨nd,i,j,pair,mi,mj⟩|⟨nd,c⟩|⟨nd,i,j,pair,l,h⟩|⟨nd,m,u,c⟩
  · refine .inl ⟨z,z,i,i,j,j,pair,pair,slot mi,slot mj,?_⟩
    exact nd.imp (fun h => ⟨h,h⟩) (fun h => ⟨h,h⟩)
  · exact .inr (.inl ⟨z,z,nd,nd,child c⟩)
  · exact .inr (.inr (.inl ⟨z,z,i,i,j,j,nd,nd,pair,pair,child l,child h⟩))
  refine .inr (.inr (.inr ⟨z,z,m,m,nd,nd,u,u,?_,child c⟩))
  intro i j h
  obtain rfl := ((hs _ _).mp h.2.2).2.2
  exact ((u _).mp h.1).imp slot (fun e => ⟨e,e⟩)

theorem Ren.atom {R : U → U → Prop} (fn : FiniteOrd V n) (fm : FiniteOrd V m)
    (mi : Mem V i n) (mj : Mem V j m) (mk : Mem V k n) (ml : Mem V l m)
    (a : R i j) (c : R k l) (p : Graph.Pair V u i k) (q : Graph.Pair V v j l)
    (nd : (Node V f n 0 u ∧ Node V g m 0 v) ∨ (Node V f n 1 u ∧ Node V g m 1 v)) :
    Ren V n m f g R := by
  have wf := kp_well_atom H fn (nd.imp And.left And.left) p mi mk
  have wg := kp_well_atom H fm (nd.imp And.right And.right) q mj ml
  obtain ⟨x,hx⟩ := wf.1
  obtain ⟨y,hy⟩ := wg.1
  obtain ⟨d,e⟩ := H.kp.adjoin n f
  obtain ⟨z,h⟩ := H.kp.adjoin m g
  obtain ⟨w,o⟩ := H.kp.adjoin z x
  obtain ⟨b,t⟩ := H.kp.adjoin w y
  obtain ⟨r,hr⟩ := H.kp.relation d z (R:=fun u v => u=f ∧ v=g) (D1.bounded (by kp_form))
  obtain ⟨s,hs⟩ := H.kp.relation n m (R:=fun u v => u=i ∧ v=j ∨ u=k ∧ v=l) (D1.bounded (by kp_form))
  have mg := (h g).mpr (.inr rfl)
  refine ⟨b,r,s,?_,⟨(t g).mpr (.inl ((o g).mpr (.inl mg))),
    (hr _ _).mpr ⟨(e f).mpr (.inr rfl),mg,rfl,rfl⟩,
    ⟨x,(t _).mpr (.inl ((o _).mpr (.inr rfl))),hx⟩,⟨y,(t _).mpr (.inr rfl),hy⟩⟩,?_⟩
  · rintro n' m' f' g' ⟨_,key,⟨_,_,fl⟩,⟨_,_,gl⟩⟩
    obtain ⟨_,_,rfl,rfl⟩ := (hr _ _).mp key
    obtain rfl := hx.fst fl
    obtain rfl := hy.fst gl
    exact ⟨wf,wg,.inl ⟨u,v,i,j,k,l,p,q,
      ⟨mi,mj,(hs _ _).mpr ⟨mi,mj,.inl ⟨rfl,rfl⟩⟩⟩,
      ⟨mk,ml,(hs _ _).mpr ⟨mk,ml,.inr ⟨rfl,rfl⟩⟩⟩,nd⟩⟩
  intro a' b' slot
  rcases ((hs _ _).mp slot.2.2).2.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact a
  exact c

/-- 同一域槽 j 上的守卫。领域可为数域或集合域。 -/
theorem guard_mem (fn : FiniteOrd V n) (fm : FiniteOrd V m) (succ : Check.Succ V n m)
    (mi : Mem V i n) (mj : Mem V j n) (e : Node V f m 1 u) (h : Node V g n 1 v)
    (p : Graph.Pair V u n j) (q : Graph.Pair V v i j) :
    GuardPut V n m i (some f) (some g) :=
  Ren.atom (R:=fun a b => a=b ∨ a=n ∧ b=i) H fm fn ((succ _).mpr (.inr rfl)) mi
    ((succ _).mpr (.inl mj)) mj (.inr ⟨rfl,rfl⟩) (.inl rfl) p q (.inr ⟨e,h⟩)

end R5TruthLogic
