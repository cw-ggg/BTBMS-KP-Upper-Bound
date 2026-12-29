import R5KPointsCut
import R5KVectorKey
namespace R5KPoints
open GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
    {f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 : X → U}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z : U}
open R5KVector
variable [Nonempty U] {P Q : U → Prop}

def Coded (V : Relation U) (c d : U) (P : U → Prop) :=
  ∃ y, Mem V y d ∧ ∀ z, Mem V z c → (Mem V z y ↔ P z)

omit [Nonempty U] in
theorem Coded.congr (l : Coded V c d P) (h : ∀ z, Mem V z c → (P z ↔ Q z)) :
    Coded V c d Q := by
  obtain ⟨y,m,t⟩ := l
  exact ⟨y,m,fun _ n => (t _ n).trans (h _ n)⟩

omit [Nonempty U] in
theorem Coded.union (l : Coded V c d P) (r : Coded V c d Q) (e : Elementary V c d) :
    Coded V c d (fun x => P x ∨ Q x) := by
  obtain ⟨x,m,t⟩ := l
  obtain ⟨y,n,u⟩ := r
  obtain ⟨p,v,h⟩ := e.double _ m _ n
  obtain ⟨b,k,g⟩ := e.sum _ v
  refine ⟨b,k,fun z l => (KP.sum_iff g z).trans (Iff.trans ?_ (or_congr (t _ l) (u _ l)))⟩
  constructor
  · rintro ⟨i,ip,zi⟩
    rcases (h _).mp ip with rfl|rfl
    · exact .inl zi
    exact .inr zi
  exact fun q => q.elim (fun j => ⟨_,(h _).mpr (.inl rfl),j⟩)
    (fun j => ⟨_,(h _).mpr (.inr rfl),j⟩)

structure Pool (H : Core V) (c d : U) : Prop where
  elem : Elementary V c d
  numbers : Sub V H.omega d

namespace Pool
variable {H : Core V} (A : Pool H c d)
include A

omit [Nonempty U] in
theorem none (h : ∀z, ¬ P z) : Coded V c d P := by
  obtain ⟨x,m,t⟩ := H.least.1.1
  exact ⟨x,A.numbers _ m,fun z _ => iff_of_false (t _) (h z)⟩

omit [Nonempty U] in
theorem one (m : Mem V x d) (eq : ∀z, P z ↔ z=x) : Coded V c d P := by
  obtain ⟨y,n,t⟩ := A.elem.double _ m _ m
  exact ⟨y,n,fun z _ => (t z).trans (or_self_iff.trans (eq z).symm)⟩

theorem collect_nat (num : Mem V n H.omega) {R : U → U → Prop}
    (test : Def V (up {id} id) (fun z : U × U => R z.1 z.2))
    (base : ∀ i, Mem V i n → Coded V c d (R i)) :
    Coded V c d (fun z => ∃ i, Mem V i n ∧ R i z) := by
  obtain ⟨r,u⟩ := H.kp.relation n c (R:=R) (.bounded test)
  let B := fun j => Coded V c d (fun z => ∃i, Mem V i j ∧ Graph.Entry V r i z)
  have t : Def V {id} (fun j => Upto V n j → B j) := by unfold B Coded; kp_form
  have p : ∀ j, Mem V j H.omega → Upto V n j → B j := by
    refine H.kp.nat_induct H.least (.small t) ?_ ?_
    · intro j e _
      exact A.none (fun _ ⟨_,m,_⟩ => e _ m)
    intro i _ ih j s m
    have v := m.sub (PairLex.member_ord H.ord num) ((s i).mpr (.inr rfl))
    refine ((ih (.inl v)).union (base i v) A.elem).congr ?_
    intro z l
    constructor
    · rintro (⟨i',k,q⟩|q)
      · exact ⟨_,(s _).mpr (.inl k),q⟩
      exact ⟨_,(s _).mpr (.inr rfl),(u _ _).mpr ⟨v,l,q⟩⟩
    rintro ⟨i',g,q⟩
    rcases (s i').mp g with h|rfl
    · exact .inl ⟨_,h,q⟩
    exact .inr ((u _ _).mp q).2.2
  refine (p n num (.inr rfl)).congr ?_
  intro z m
  exact ⟨fun ⟨i,l,q⟩ => ⟨i,l,((u _ _).mp q).2.2⟩,
    fun ⟨i,l,q⟩ => ⟨i,l,(u _ _).mpr ⟨l,m,q⟩⟩⟩

theorem tuple (safe : SafeHull V c) (num : Mem V n H.omega) (f0 : Graph.OnDomain V f n)
    (vals : ∀ i x, Graph.Entry V f i x → Mem V x d) : Mem V f d := by
  let R := fun i z => ∃x, Mem V x d ∧ Graph.Entry V f i x ∧ Graph.Pair V z i x
  have t : Def V (up {id} id) (fun z : U × U => R z.1 z.2) := by unfold R; kp_form
  have at_i (i) (m : Mem V i n) : Coded V c d (R i) := by
    obtain ⟨x,w,_⟩ := f0.2 _ m
    obtain ⟨p,l,q⟩ := A.elem.pair _ (A.numbers _ (H.ord.1 _ num _ m)) _ (vals _ _ w)
    apply A.one l
    intro z
    constructor
    · rintro ⟨y,_,e,r⟩
      obtain rfl := f0.single w e
      exact H.same_pair r q
    rintro rfl
    exact ⟨x,vals _ _ w,w,q⟩
  obtain ⟨b,m,e⟩ := A.collect_nat num t at_i
  have eq : f=b := by
    refine H.ext _ _ ?_
    intro z
    constructor
    · intro l
      obtain ⟨i,x,v,q⟩ := f0.1 _ l
      have w : Graph.Entry V f i x := ⟨z,l,q⟩
      obtain ⟨p,pd,r⟩ := A.elem.pair _ (A.numbers _ (H.ord.1 _ num _ v)) _ (vals _ _ w)
      exact (e _ (A.elem.sub _ (H.same_pair r q ▸ pd))).mpr ⟨i,v,x,vals _ _ w,w,q⟩
    intro l
    obtain ⟨i,_,x,_,⟨p,y,u⟩,q⟩ := (e _ (safe.1 _ (A.elem.sub _ m) _ l)).mp l
    exact H.same_pair u q ▸ y
  exact eq.symm ▸ m

end Pool
end
end R5KPoints
