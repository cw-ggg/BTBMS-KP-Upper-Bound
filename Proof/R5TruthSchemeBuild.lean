import R5TruthSchemeNumber

/-! 可组合的插槽证书。先裁去越出目标池的边，再对合取合并两个证书。 -/
set_option autoImplicit false
namespace R5TruthScheme
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef Parse Truth R5AdmissibleSemantics R5UpperTruth
variable {U : Type} {V : Relation U} {h n m i j k l f g r b v w x y z p q : U}

theorem Step.weaken (s : Step V h b r f g n m) {c t : U}
    (up : ∀u v, Link V b r u v → Link V c t u v) : Step V h c t f g n m := by
  cases s with
  | atom a u v p q s t x y k l => exact .atom a u v p q s t x y k l
  | neg a b c d e => exact .neg a b (up _ _ c) d e
  | conj a b c d e f w x y z => exact .conj a b c d (up _ _ e) (up _ _ f) w x y z
  | ex a b c d e f w x => exact .ex a b c d e (up _ _ f) w x

def Closed (V : Relation U) (h b r : U) := ∀u v, Graph.Entry V r u v →
  Mem V v b ∧ ∃n m, Well V u n ∧ Well V v m ∧ Step V h b r u v n m

variable (H : Core V) [Nonempty U]
include H

theorem Shift.clean (s : Shift V h f g) : ∃b r, Link V b r f g ∧ Closed V h b r := by
  obtain ⟨b,r,a,c⟩ := s
  obtain ⟨t,p⟩ := H.kp.separate r (P:=fun z => ∃j, Mem V j b ∧
    ∃u, Mem V u z ∧ ∃i, Mem V i u ∧ Graph.Pair V z i j) (by kp_form)
  have up : ∀u v, Link V b r u v → Link V b t u v := by
    rintro u v ⟨m,z,w,e⟩
    obtain ⟨k,l,q⟩ := e.coords.mpr (.inl rfl)
    exact ⟨m,z,(p _).mpr ⟨w,v,m,k,l,u,q,e⟩,e⟩
  refine ⟨b,t,up _ _ a,?_⟩
  rintro u v ⟨z,m,e⟩
  obtain ⟨w,j,mj,_,_,_,_,q⟩ := (p _).mp m
  obtain ⟨rfl,rfl⟩ := e.injective q
  obtain ⟨n,l,wn,wl,d⟩ := c _ _ ⟨mj,z,w,e⟩
  exact ⟨mj,n,l,wn,wl,d.weaken up⟩

omit [Nonempty U] in
theorem close (cl : Closed V h b r) (wf : Well V f n) (wg : Well V g m)
    (s : Step V h b r f g n m) : Shift V h f g := by
  obtain ⟨z,p⟩ := kp_pair H f g
  obtain ⟨c,u⟩ := H.kp.adjoin b g
  obtain ⟨t,e⟩ := H.kp.adjoin r z
  have up : ∀u' v, Link V b r u' v → Link V c t u' v := by
    rintro _ _ ⟨m,j,l,a⟩
    exact ⟨(u _).mpr (.inl m),j,(e _).mpr (.inl l),a⟩
  refine ⟨c,t,⟨(u _).mpr (.inr rfl),z,(e _).mpr (.inr rfl),p⟩,?_⟩
  rintro x y ⟨_,j,l,q⟩
  rcases (e _).mp l with l|l
  · obtain ⟨_,_,_,a,b,k⟩ := cl x y ⟨j,l,q⟩
    exact ⟨_,_,a,b,k.weaken up⟩
  subst j
  obtain ⟨rfl,rfl⟩ := q.injective p
  exact ⟨_,_,wf,wg,s.weaken up⟩

def Built (V : Relation U) (h n m f g : U) := Well V f n ∧ Well V g m ∧ Shift V h f g

omit [Nonempty U] in
theorem Built.atom (cn : FiniteOrd V n) (cm : FiniteOrd V m) (mi : Mem V i n) (mj : Mem V j n)
    (mk : Mem V k m) (ml : Mem V l m) (s : Slot V h i k) (u : Slot V h j l)
    (e : Graph.Pair V p i j) (b : Graph.Pair V q k l)
    (a : (Node V f n 0 p ∧ Node V g m 0 q) ∨ (Node V f n 1 p ∧ Node V g m 1 q)) :
    Built V h n m f g := by
  have wf := kp_well_atom H cn (a.imp And.left And.left) e mi mj
  have wg := kp_well_atom H cm (a.imp And.right And.right) b mk ml
  obtain ⟨x,_,z⟩ := H.least.1.1
  have cl : Closed V h x x := fun _ _ ⟨_,l,_⟩ => (z _ l).elim
  refine ⟨wf,wg,close H cl wf wg ?_⟩
  rcases a with ⟨a,c⟩|⟨a,c⟩
  · exact .atom false a c e b mi mj mk ml s u
  exact .atom true a c e b mi mj mk ml s u

theorem Built.neg (e : Built V h n m p q) (l : Node V f n 2 p) (u : Node V g m 2 q) :
    Built V h n m f g := by
  obtain ⟨wp,wq,s⟩ := e
  obtain ⟨_,_,k,c⟩ := Shift.clean H s
  have wf := kp_well_not H wp.root.1 l wp
  have wg := kp_well_not H wq.root.1 u wq
  exact ⟨wf,wg,close H c wf wg (.neg l u k wp wq)⟩

theorem Built.ex (e : Built V h i j p q) (cn : FiniteOrd V n) (cm : FiniteOrd V m)
    (l : Node V f n 4 p) (u : Node V g m 4 q) (v : Check.Succ V n i) (w : Check.Succ V m j)
    (z : Slot V h n m) : Built V h n m f g := by
  obtain ⟨wp,wq,s⟩ := e
  obtain ⟨_,_,k,c⟩ := Shift.clean H s
  have wf := kp_well_ex H cn l v wp
  have wg := kp_well_ex H cm u w wq
  exact ⟨wf,wg,close H c wf wg (.ex l u v w z k wp wq)⟩

theorem Built.conj (a : Built V h n m i k) (e : Built V h n m j l)
    (s : Node V f n 3 p) (u : Node V g m 3 q) (o : Graph.Pair V p i j) (v : Graph.Pair V q k l) :
    Built V h n m f g := by
  obtain ⟨wi,wk,si⟩ := a
  obtain ⟨wj,wl,sj⟩ := e
  obtain ⟨b,r,ik,c⟩ := Shift.clean H si
  obtain ⟨b',r',jl,c'⟩ := Shift.clean H sj
  obtain ⟨B,P⟩ := H.kp.merge b b'
  obtain ⟨T,Q⟩ := H.kp.merge r r'
  have left : ∀x y, Link V b r x y → Link V B T x y := by
    rintro _ _ ⟨m,z,w,p⟩
    exact ⟨(P _).mpr (.inl m),z,(Q _).mpr (.inl w),p⟩
  have right : ∀x y, Link V b' r' x y → Link V B T x y := by
    rintro _ _ ⟨m,z,w,p⟩
    exact ⟨(P _).mpr (.inr m),z,(Q _).mpr (.inr w),p⟩
  have cl : Closed V h B T := by
    rintro x y ⟨z,m,e⟩
    rcases (Q _).mp m with l|l
    · obtain ⟨h,_,_,a,b,t⟩ := c x y ⟨z,l,e⟩
      exact ⟨(P _).mpr (.inl h),_,_,a,b,t.weaken left⟩
    obtain ⟨h,_,_,a,b,t⟩ := c' x y ⟨z,l,e⟩
    exact ⟨(P _).mpr (.inr h),_,_,a,b,t.weaken right⟩
  have wf := kp_well_and H wi.root.1 s o wi wj
  have wg := kp_well_and H wk.root.1 u v wk wl
  exact ⟨wf,wg,close H cl wf wg (.conj s u o v (left _ _ ik) (right _ _ jl) wi wj wk wl)⟩

end R5TruthScheme
