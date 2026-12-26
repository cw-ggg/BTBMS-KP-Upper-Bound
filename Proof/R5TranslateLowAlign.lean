import R5TruthLogicRen
import R5TruthSchemeSwap

/-! 对齐两张内部树。允许右树在一步之前多一对否定；例如带标记全称的存在体。
    Link、Step 和有界归纳谓词沿用 R5TruthLogicRen。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5TranslateLow
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second BoundedDef Parse Truth R5AdmissibleSemantics
open R5TruthLogic (Slot Link Transport Sync)
variable {U : Type} {V : Relation U} {a d t v w n m b r s f g p q i j x y : U}

def Strip (V : Relation U) (m g q : U) := g=q ∨ ∃ z, Node V g m 2 z ∧ Node V z m 2 q

def Coherent (V : Relation U) (b r s : U) := ∀ n m f g, Link V b r n m f g →
  Well V f n ∧ Well V g m ∧ ∃ q, Well V q m ∧ Strip V m g q ∧ R5TruthLogic.Step V b r s n m f q

def Align (V : Relation U) (n m f g : U) (R : U → U → Prop) :=
  ∃ b r s, Coherent V b r s ∧ Link V b r n m f g ∧ ∀ i j, Slot V s n m i j → R i j

variable (H : Core V) (row : RowTest V a d t)
include H row

theorem strip_iff (h : Strip V m g q) (wg : Well V g m) (wq : Well V q m) (mw : Mem V w d)
    (fw : R5AdmissibleSemantics.Fits V a w m) : Graph.Entry V t g w ↔ Graph.Entry V t q w := by
  rcases h with rfl|⟨_,l,k⟩
  · rfl
  exact (node_iff H row l wg mw fw).trans ((not_congr (node_iff H row k
    (kp_well_not H wq.root.1 k wq) mw fw)).trans not_not)

theorem step_align (c : Coherent V b r s)
    (four : ∀ u, Parse.Descent.Path V 4 f u → Transport V H.omega a d t b r s u)
    (six : ∀ u, Parse.Descent.Path V 6 f u → Transport V H.omega a d t b r s u) :
    Transport V H.omega a d t b r s f := by
  intro g _ n mn m mm link v mv w mw fv fw sync
  obtain ⟨wf,wg,q₀,w₀,strip,h⟩ := c _ _ _ _ link
  have lv := (fits_iff row mv).mp fv
  have lw := (fits_iff row mw).mp fw
  refine Iff.trans ?_ (strip_iff H row strip wg w₀ mw fw).symm
  rcases h with ⟨u,l,i,j,k,o,I,J,a₀,b₀,nd⟩|⟨p,q,e,l,r₀⟩|⟨u,l,p,q,x,y,e,h₀,I,J,a₀,b₀⟩|
    ⟨p,q,x,y,e,l,sx,sy,lift,ch⟩
  · obtain ⟨z,_,zi,zj⟩ := sync i a₀.1 j a₀.2.1 a₀.2.2
    obtain ⟨z',_,zk,zo⟩ := sync k b₀.1 o b₀.2.1 b₀.2.2
    rcases nd with ⟨e,h⟩|⟨e,h⟩
    · exact ((node_iff H row e wf mv fv).trans (atom_iff false I lv zi zk)).trans
        ((node_iff H row h w₀ mw fw).trans (atom_iff false J lw zj zo)).symm
    exact ((node_iff H row e wf mv fv).trans (atom_iff true I lv zi zk)).trans
      ((node_iff H row h w₀ mw fw).trans (atom_iff true J lw zj zo)).symm
  · rw [node_iff H row e wf mv fv,node_iff H row l w₀ mw fw]
    exact not_congr (four _ (e.down (i:=0) rfl) _ r₀.1 _ mn _ mm r₀ _ mv _ mw fv fw sync)
  · rw [node_iff H row e wf mv fv,node_iff H row h₀ w₀ mw fw]
    exact (conj_iff I).trans ((and_congr
      (six _ (e.down (i:=2) (Parse.Descent.below (k:=0) I (.inl rfl) rfl)) _ a₀.1 _ mn _ mm
        a₀ _ mv _ mw fv fw sync)
      (six _ (e.down (i:=2) (Parse.Descent.below (k:=0) I (.inr rfl) rfl)) _ b₀.1 _ mn _ mm
        b₀ _ mv _ mw fv fw sync)).trans (conj_iff J).symm)
  rw [node_iff H row e wf mv fv,node_iff H row l w₀ mw fw]
  change SomeValue V a d t p v ↔ SomeValue V a d t q w
  obtain ⟨wp,wq,_⟩ := c _ _ _ _ ch
  have next := four _ (e.down (i:=0) rfl) _ ch.1 _ (wp.root.1 _ H.least.1) _ (wq.root.1 _ H.least.1) ch
  have h {z u u'} (mz : Mem V z a) (mu : Mem V u d) (mu' : Mem V u' d)
      (ap : Val.Append V v z u) (ap' : Val.Append V w z u') :=
    next _ mu _ mu' ((fits_iff row mu).mpr (kp_push_length H row mu lv sx ap))
      ((fits_iff row mu').mpr (kp_push_length H row mu' lw sy ap')) (sync.push H lift lv lw mz ap ap')
  constructor
  · rintro ⟨z,u,mz,mu,ap,k⟩
    obtain ⟨u',mu',ap'⟩ := row.1.2.2 _ mw _ mz
    exact ⟨z,u',mz,mu',ap',(h mz mu mu' ap ap').mp k⟩
  rintro ⟨z,u',mz,mu',ap',k⟩
  obtain ⟨u,mu,ap⟩ := row.1.2.2 _ mv _ mz
  exact ⟨z,u,mz,mu,ap,(h mz mu mu' ap ap').mpr k⟩

variable [Nonempty U]

theorem aligned (c : Coherent V b r s) (f : U) : Transport V H.omega a d t b r s f := by
  have small : Def V {id} (Transport V H.omega a d t b r s) := by
    unfold Transport R5AdmissibleSemantics.Fits Link Sync
    kp_form
  exact H.descend small (fun _ => step_align H row c) f

theorem Align.transfer {R : U → U → Prop} (e : Align V n m f g R)
    (mv : Mem V v d) (mw : Mem V w d) (lv : Graph.OnDomain V v n) (lw : Graph.OnDomain V w m)
    (agree : ∀ i j, Mem V i n → Mem V j m → R i j → ∃ z, Graph.Entry V v i z ∧ Graph.Entry V w j z) :
    Graph.Entry V t f v ↔ Graph.Entry V t g w := by
  obtain ⟨_,_,_,c,k,h⟩ := e
  obtain ⟨wf,wg,_⟩ := c _ _ _ _ k
  refine aligned H row c f _ k.1 _ (wf.root.1 _ H.least.1) _ (wg.root.1 _ H.least.1) k
    _ mv _ mw ((fits_iff row mv).mpr lv) ((fits_iff row mw).mpr lw) ?_
  intro i mi j mj o
  obtain ⟨z,u,l⟩ := agree i j mi mj (h i j ⟨mi,mj,o⟩)
  obtain ⟨_,_,_,rng⟩ := (row.1.1 _).mp mv
  exact ⟨z,rng _ _ u,u,l⟩

end R5TranslateLow
