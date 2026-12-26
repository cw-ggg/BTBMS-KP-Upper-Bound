import R5UpperTruthFresh
import R5UpperTruthRecord

/-! 低型概括的外壳为 ∃w∈Y ∀x∈X (x∈w ↔ q)。q 是任意内部码。 -/
set_option autoImplicit false
namespace R5UpperTruth
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef Parse Truth R5AdmissibleSemantics
variable {U : Type} {V : Relation U} {a d t v n f i j p q y x b w : U}

def MemAt (V : Relation U) (n f i j : U) := ∃z, Node V f n 1 z ∧ Graph.Pair V z i j

def Both (V : Relation U) (n f p q : U) := ∃z, Node V f n 3 z ∧ Graph.Pair V z p q

def EqualTruth (V : Relation U) (n f p q : U) := ∃i j, Both V n f i j ∧ Imp V n i p q ∧ Imp V n j q p

def Collects (V : Relation U) (n f i j m k q : U) :=
  Check.Succ V n m ∧ Check.Succ V m k ∧ Well V q k ∧
  ∃r s u z y a h g b, Node V f n 4 r ∧ Both V m r s u ∧ MemAt V m s n j ∧
    Node V u m 2 z ∧ Node V z m 4 y ∧ Both V k y a h ∧ MemAt V k a m i ∧
    Node V h k 2 g ∧ EqualTruth V k g b q ∧ MemAt V k b m n

variable (H : Core V) (r : RowTest V a d t)
include H r

theorem memAt_iff (s : MemAt V n f i j) (m : Mem V v d) (l : Graph.OnDomain V v n)
    (ei : Graph.Entry V v i x) (ej : Graph.Entry V v j y) :
    Well V f n ∧ (Graph.Entry V t f v ↔ Mem V x y) := by
  obtain ⟨z,e,p⟩ := s
  obtain ⟨k,g,h,_⟩ := (r.1.1 _).mp m
  obtain rfl := H.same_length l h
  have u := kp_well_atom H g (.inr e) p (l.domain ei) (l.domain ej)
  exact ⟨u,(node_iff H r e u m ((fits_iff r m).mpr l)).trans (atom_iff true p l ei ej)⟩

theorem eq_iff (s : EqualTruth V n f p q) (m : Mem V v d) (l : Graph.OnDomain V v n)
    (wp : Well V p n) (wq : Well V q n) :
    Graph.Entry V t f v ↔ (Graph.Entry V t p v ↔ Graph.Entry V t q v) := by
  obtain ⟨i,j,⟨z,e,h⟩,u,k⟩ := s
  have wf := kp_well_and H wp.root.1 e h (imp_build H u wp wq) (imp_build H k wq wp)
  have fv := (fits_iff r m).mpr l
  exact (node_iff H r e wf m fv).trans ((conj_iff h).trans
    ((and_congr (imp_iff H r u wp wq m fv) (imp_iff H r k wq wp m fv)).trans
      iff_iff_implies_and_implies.symm))

theorem collect {m k X Y W : U} (shape : Collects V n f i j m k q) (wf : Well V f n)
    (mv : Mem V v d) (lv : Graph.OnDomain V v n) (xi : Graph.Entry V v i X) (yj : Graph.Entry V v j Y)
    (wa : Mem V W a) (wy : Mem V W Y)
    (matchQ : ∀u, Mem V u d → Val.Append V v W u → ∀x, Mem V x X →
      ∀w, Mem V w d → Val.Append V u x w → (Mem V x W ↔ Graph.Entry V t q w)) :
    Graph.Entry V t f v := by
  obtain ⟨s,c,wq,R,S,u,z,y,A,h,g,b,ef,⟨p,eR,o⟩,eS,eu,ez,⟨l,ey,a'⟩,eA,eh,eq,eb⟩ := shape
  obtain ⟨v',mv',ap⟩ := r.1.2.2 _ mv _ wa
  have lv' := kp_push_length H r mv' lv s ap
  have we : Graph.Entry V v' n W := (ap.kp_entry H lv).mpr (.inr ⟨rfl,rfl⟩)
  have hS := memAt_iff H r eS mv' lv' we ((app_sub ap).move yj)
  apply (node_iff H r ef wf mv ((fits_iff r mv).mpr lv)).mpr
  refine (show SomeValue V a d t R v from ⟨W,v',wa,mv',ap,?_⟩)
  obtain ⟨_,pool,mem,tree⟩ := wf
  obtain ⟨m',s',child⟩ := (show Quant V pool n R from (tree _ mem).kp_args H ef)
  have same : m=m' := H.ext _ _ fun i => (s i).trans (s' i).symm
  subst m'
  have wr := Child.well child tree
  obtain ⟨_,_,o',_,right⟩ := (show Fork V pool m p from (tree _ child.1).kp_args H eR)
  obtain ⟨rfl,rfl⟩ := o.injective o'
  have fit := (fits_iff r mv').mpr lv'
  apply (node_iff H r eR wr mv' fit).mpr
  refine (conj_iff o).mpr ⟨hS.2.mpr wy,(node_iff H r eu (right.well tree) mv' fit).mpr ?_⟩
  intro e
  obtain ⟨x,w,_,mw,ax,tY⟩ := (show SomeValue V a d t y v' from at_node H r ez e)
  obtain ⟨a0,h0⟩ := (conj_iff a').mp (at_node H r ey tY)
  have lw := kp_push_length H r mw lv' c ax
  have xe : Graph.Entry V w m x := (ax.kp_entry H lv').mpr (.inr ⟨rfl,rfl⟩)
  have hx := (memAt_iff H r eA mw lw xe ((app_sub ax).move ((app_sub ap).move xi))).2.mp a0
  have hb := memAt_iff H r eb mw lw xe ((app_sub ax).move we)
  exact (show ¬Graph.Entry V t g w from at_node H r eh h0)
    ((eq_iff H r eq mw lw hb.1 wq).mpr (hb.2.trans (matchQ v' mv' ap x hx w mw ax)))

end R5UpperTruth
