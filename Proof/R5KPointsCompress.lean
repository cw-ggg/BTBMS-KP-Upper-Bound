import R5KPointsTrace
namespace R5KPoints
open GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
    {f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 : X → U}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z : U}
open R5KVector
variable [Nonempty U] {D : Stage V a k} {B : Stock D}

namespace Stock
variable (B : Stock D)

def Accept (c g u y h : U) := ∃ n, Mem V n D.C.omega ∧ ∃ r, Mem V r c ∧
  Graph.Pair V u n r ∧ Place V n a h ∧ Sub V r h ∧
  ∀ t, Mem V t B.forms → Template V D.C.omega k n t → ∀ i, Mem V i n →
  ∀ j, Mem V j D.C.omega → Upto V n j →
  ∀ z, Mem V z y → Mark V c t i j z → TrueAt D g n h a t i j

set_option maxHeartbeats 800000 in
theorem check_accept (c g : U) (l : Term Γ f0) (m : Term Γ f1) (o : Term Γ f2) :
    Def V Γ (fun z => B.Accept c g (f0 z) (f1 z) (f2 z)) := by
  unfold Accept Mark TrueAt; kp_form
  all_goals first | apply check_place | apply check_template | apply check_atom
  all_goals kp_form

def request (c g : U) : Request V := ⟨B.Accept c g, B.check_accept c g⟩

end Stock

namespace Cut
variable {S : List (Request V)} (C : Cut V D.C.omega a c d p S)
include C

omit [Nonempty U] in
theorem pool : Pool D.C c d := ⟨C.elem,C.numbers⟩

theorem mask (safe : SafeHull V c) (num : Mem V n D.C.omega) (w : Place V n a f) :
    ∃ r, Mem V r d ∧ Sub V r f ∧ ∀ h, Sub V r h → Freeze V n p f h := by
  let R := fun i z => ∃x, Mem V x p ∧ Graph.Entry V f i x ∧ Graph.Pair V z i x
  have test : Def V (up {id} id) (fun z : U × U => R z.1 z.2) := by unfold R; kp_form
  have piece (i) (im : Mem V i n) : Coded V c d (R i) := by
    obtain ⟨x,_,e⟩ := w.1.read im
    by_cases m : Mem V x p
    · obtain ⟨z,l,q⟩ := C.elem.pair _ (C.numbers _ (D.C.ord.1 _ num _ im)) _ ((C.segment _).mp m).2
      apply C.pool.one l
      intro y
      constructor
      · rintro ⟨_,_,v,r⟩
        obtain rfl := w.1.1.single e v
        exact D.C.same_pair r q
      rintro rfl
      exact ⟨x,m,e,q⟩
    exact C.pool.none (fun _ ⟨_,l,v,_⟩ => m ((w.1.1.single v e) ▸ l))
  obtain ⟨r,rd,o⟩ := C.pool.collect_nat num test piece
  refine ⟨r,rd,?_,?_⟩
  · intro z l
    obtain ⟨i,_,x,_,⟨_,v,q⟩,e⟩ := (o _ (safe.1 _ (C.elem.sub _ rd) _ l)).mp l
    exact D.C.same_pair q e ▸ v
  intro h sub i im x xp v
  obtain ⟨z,l,q⟩ := C.elem.pair _ (C.numbers _ (D.C.ord.1 _ num _ im)) _ ((C.segment _).mp xp).2
  exact ⟨z,sub _ ((o _ (C.elem.sub _ l)).mpr ⟨i,im,x,xp,v,q⟩),q⟩

theorem positive (safe : SafeHull V c) (ac : Mem V a c) (bt : Mem V B.tuples c)
    (req : B.request c g ∈ S) : Positive D g p := by
  intro n nw f place
  obtain ⟨r,rd,sr,fix⟩ := C.mask safe nw place
  obtain ⟨y,yd,trace⟩ := C.pool.trace B safe nw g f
  obtain ⟨u,ud,pair⟩ := C.elem.pair _ (C.numbers _ nw) _ rd
  have accepts : B.Accept c g u y f := by
    refine ⟨n,nw,r,C.elem.sub _ rd,pair,place,sr,?_⟩
    intro t _ tt i im j _ jm z zy mark
    obtain ⟨_,_,_,_,_,_,mark',atom⟩ := (trace _ (safe.1 _ (C.elem.sub _ yd) _ zy)).mp zy
    obtain ⟨rfl,rfl,rfl⟩ := mark'.inj mark
    exact atom
  obtain ⟨h,hd,n',_,r',_,e,atop,pin,good⟩ := C.closed _ req u ud y yd
    ⟨f,safe.1 _ bt _ (B.has D.endpoint nw place),accepts⟩
  obtain ⟨rfl,rfl⟩ := e.injective pair
  have low (i x) (v : Graph.Entry V h i x) : Mem V x p := by
    have ia := C.numbers _ (D.C.ord.1 _ nw _ (atop.1.1.domain v))
    have xa := atop.1.2 _ _ v
    obtain ⟨x',xd,u⟩ := C.lookup _ hd _ ia ⟨x,safe.1 _ ac _ xa,v⟩
    exact (C.segment _).mpr ⟨xa,atop.1.1.single u v ▸ xd⟩
  refine ⟨h,⟨⟨atop.1.1,low⟩,fun i im j jm ij x xp y yp =>
    atop.2 i im j jm ij x ((C.segment _).mp xp).1 y ((C.segment _).mp yp).1⟩,fix _ pin,?_⟩
  intro t tt i im j jm atom
  have td := C.pool.tuple safe D.len tt.1.1 (fun _ _ v => C.numbers _ (tt.1.2 _ _ v))
  have jw : Mem V j D.C.omega := jm.elim (fun m => D.C.ord.1 _ nw _ m) (fun e => e.symm ▸ nw)
  obtain ⟨z,zd,mark⟩ := C.pool.marks td (C.numbers _ (D.C.ord.1 _ nw _ im)) (C.numbers _ jw)
  exact good _ ((B.form _).mpr tt.1) tt _ im _ jw jm _
    ((trace z (C.elem.sub _ zd)).mpr ⟨t,tt,i,im,j,jm,mark,atom⟩) mark

end Cut
end
end R5KPoints
