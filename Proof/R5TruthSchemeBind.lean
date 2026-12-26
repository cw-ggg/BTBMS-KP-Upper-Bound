import R5TruthSchemeShift

/-! 纯隶属语言中的有界量词。所有元数及子式均为内部对象。 -/
set_option autoImplicit false
namespace R5TruthScheme
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef Parse Truth R5AdmissibleSemantics R5UpperTruth
variable {U : Type} {V : Relation U} {a d t h n m i j k l f g r b v w x y z : U}

def BAll (V : Relation U) (n f i m g : U) := Check.Succ V n m ∧
  ∃p q u w, Node V f n 2 p ∧ Node V p n 4 q ∧ Both V m q u w ∧ MemAt V m u n i ∧ Node V w m 2 g

variable (H : Core V) (R : RowTest V a d t)
include H

theorem succ_fin (c : FiniteOrd V n) (s : Check.Succ V n m) : FiniteOrd V m := by
  obtain ⟨p,t,l⟩ := kp_finite_succ H c
  exact H.ext _ _ (fun i => (t i).trans (s i).symm) ▸ l

theorem make_mem (n i j : U) : ∃f, MemAt V n f i j := by
  obtain ⟨z,k⟩ := kp_pair H i j
  obtain ⟨f,l⟩ := kp_node_exists H n 1 z
  exact ⟨f,z,l,k⟩

theorem make_imp (n i j : U) : ∃f, Imp V n f i j := by
  obtain ⟨z,k⟩ := kp_node_exists H n 2 j
  obtain ⟨y,l⟩ := kp_pair H i z
  obtain ⟨x,p⟩ := kp_node_exists H n 3 y
  obtain ⟨f,e⟩ := kp_node_exists H n 2 x
  exact ⟨f,x,y,z,e,p,l,k⟩

theorem make_all (s : Check.Succ V n m) (i g : U) : ∃f, BAll V n f i m g := by
  obtain ⟨u,e⟩ := make_mem H m n i
  obtain ⟨w,k⟩ := kp_node_exists H m 2 g
  obtain ⟨z,r⟩ := kp_pair H u w
  obtain ⟨q,b⟩ := kp_node_exists H m 3 z
  obtain ⟨p,c⟩ := kp_node_exists H n 4 q
  obtain ⟨f,d⟩ := kp_node_exists H n 2 p
  exact ⟨f,s,p,q,u,w,d,c,⟨z,b,r⟩,e,k⟩

theorem mem_well (e : MemAt V n f i j) (c : FiniteOrd V n) (u : Mem V i n) (l : Mem V j n) :
    Well V f n := by
  obtain ⟨_,q,r⟩ := e
  exact kp_well_atom H c (.inr q) r u l

theorem all_well (e : BAll V n f i m g) (c : FiniteOrd V n) (u : Mem V i n) (l : Well V g m) :
    Well V f n := by
  obtain ⟨s,_,_,_,_,e,k,⟨_,b,z⟩,a,r⟩ := e
  have j := succ_fin H c s
  exact kp_well_not H c e (kp_well_ex H c k s (kp_well_and H j b z
    (mem_well H a j ((s _).mpr (.inr rfl)) ((s _).mpr (.inl u))) (kp_well_not H j r l)))

include R

theorem all_iff (e : BAll V n f i m g) (l : Well V g m) (mv : Mem V v d)
    (lv : Graph.OnDomain V v n) (ei : Graph.Entry V v i x) :
    Graph.Entry V t f v ↔ ∀y, Mem V y a → Mem V y x →
      ∀w, Mem V w d → Val.Append V v y w → Graph.Entry V t g w := by
  obtain ⟨j,c,h,_⟩ := (R.1.1 _).mp mv
  obtain rfl := H.same_length lv h
  obtain ⟨s,p,q,u,z,e,k,⟨_,b,o⟩,a',r⟩ := e
  have j := succ_fin H c s
  have wu := mem_well H a' j ((s _).mpr (.inr rfl)) ((s _).mpr (.inl (lv.domain ei)))
  have wz := kp_well_not H j r l
  have wq := kp_well_and H j b o wu wz
  have wp := kp_well_ex H c k s wq
  have wf := kp_well_not H c e wp
  have fv := (fits_iff R mv).mpr lv
  have clause {y w} (mw : Mem V w d) (aw : Val.Append V v y w) :
      Graph.Entry V t q w ↔ Mem V y x ∧ ¬Graph.Entry V t g w := by
    have lw := kp_push_length H R mw lv s aw
    have fw := (fits_iff R mw).mpr lw
    have ey : Graph.Entry V w n y := (aw.kp_entry H lv).mpr (.inr ⟨rfl,rfl⟩)
    exact (node_iff H R b wq mw fw).trans ((conj_iff o).trans (and_congr
      (memAt_iff H R a' mw lw ey ((app_sub aw).move ei)).2 (node_iff H R r wz mw fw)))
  rw [node_iff H R e wf mv fv]
  change (¬Graph.Entry V t p v) ↔ _
  rw [node_iff H R k wp mv fv]
  change (¬SomeValue V a d t q v) ↔ _
  constructor
  · intro no y my t w mw aw
    exact Classical.byContradiction fun ng => no ⟨y,w,my,mw,aw,(clause mw aw).mpr ⟨t,ng⟩⟩
  rintro all ⟨y,w,my,mw,aw,qw⟩
  obtain ⟨t,ng⟩ := (clause mw aw).mp qw
  exact ng (all y my t w mw aw)

end R5TruthScheme
