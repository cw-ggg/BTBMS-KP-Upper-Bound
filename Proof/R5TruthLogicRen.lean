import R5TruthLogicTable

/-! 两棵内部树可有不同元数。s 是槽对表，r 是子式对表，b 界定载荷及右子式。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5TruthLogic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second BoundedDef Parse Truth R5AdmissibleSemantics
variable {U : Type} {V : Relation U} {a d t v w n m b r s f g p q i j x y : U}

def Slot (V : Relation U) (s n m i j : U) := Mem V i n ∧ Mem V j m ∧ Graph.Entry V s i j

def Link (V : Relation U) (b r n m f g : U) :=
  Mem V g b ∧ Graph.Entry V r f g ∧
  (∃ u, Mem V u b ∧ Graph.Pair V f n u) ∧ (∃ u, Mem V u b ∧ Graph.Pair V g m u)

def Lift (V : Relation U) (s n m x y : U) :=
  ∀ i j, Slot V s x y i j → Slot V s n m i j ∨ i=n ∧ j=m

def Step (V : Relation U) (b r s n m f g : U) :=
  (∃ u v i j k l, Graph.Pair V u i k ∧ Graph.Pair V v j l ∧ Slot V s n m i j ∧ Slot V s n m k l ∧
    ((Node V f n 0 u ∧ Node V g m 0 v) ∨ (Node V f n 1 u ∧ Node V g m 1 v))) ∨
  (∃ p q, Node V f n 2 p ∧ Node V g m 2 q ∧ Link V b r n m p q) ∨
  (∃ u v p q x y, Node V f n 3 u ∧ Node V g m 3 v ∧ Graph.Pair V u p x ∧ Graph.Pair V v q y ∧
    Link V b r n m p q ∧ Link V b r n m x y) ∨
  (∃ p q x y, Node V f n 4 p ∧ Node V g m 4 q ∧ Check.Succ V n x ∧ Check.Succ V m y ∧
    Lift V s n m x y ∧ Link V b r x y p q)

def Closed (V : Relation U) (b r s : U) :=
  ∀ n m f g, Link V b r n m f g → Well V f n ∧ Well V g m ∧ Step V b r s n m f g

/-- 根部仅可读取 R 允许的槽对。内部量词同步追加，Lift 排除捕获。 -/
def Ren (V : Relation U) (n m f g : U) (R : U → U → Prop) :=
  ∃ b r s, Closed V b r s ∧ Link V b r n m f g ∧ ∀ i j, Slot V s n m i j → R i j

theorem Ren.well {R : U → U → Prop} (e : Ren V n m f g R) : Well V f n ∧ Well V g m := by
  obtain ⟨_,_,_,c,h,_⟩ := e
  exact ⟨(c _ _ _ _ h).1,(c _ _ _ _ h).2.1⟩

def Sync (V : Relation U) (a s n m v w : U) :=
  ∀ i, Mem V i n → ∀ j, Mem V j m → Graph.Entry V s i j →
    ∃ z, Mem V z a ∧ Graph.Entry V v i z ∧ Graph.Entry V w j z

def Transport (V : Relation U) (ω a d t b r s f : U) :=
  ∀ g, Mem V g b → ∀ n, Mem V n ω → ∀ m, Mem V m ω → Link V b r n m f g →
  ∀ v, Mem V v d → ∀ w, Mem V w d → R5AdmissibleSemantics.Fits V a v n →
    R5AdmissibleSemantics.Fits V a w m → Sync V a s n m v w →
    (Graph.Entry V t f v ↔ Graph.Entry V t g w)

variable (H : Core V) (row : RowTest V a d t)
include H

theorem Sync.push {z u l : U} (h : Sync V a s n m v w) (k : Lift V s n m x y)
    (lv : Graph.OnDomain V v n) (lw : Graph.OnDomain V w m) (ma : Mem V z a)
    (e : Val.Append V v z u) (e' : Val.Append V w z l) : Sync V a s x y u l := by
  intro i mi j mj o
  rcases k i j ⟨mi,mj,o⟩ with ⟨u₀,v₀,r₀⟩|⟨rfl,rfl⟩
  · obtain ⟨t,a₁,b₁,c₁⟩ := h i u₀ j v₀ r₀
    exact ⟨t,a₁,(app_sub e).move b₁,(app_sub e').move c₁⟩
  exact ⟨z,ma,(e.kp_entry H lv).mpr (.inr ⟨rfl,rfl⟩),(e'.kp_entry H lw).mpr (.inr ⟨rfl,rfl⟩)⟩

include row

theorem step_transport (c : Closed V b r s)
    (four : ∀ u, Parse.Descent.Path V 4 f u → Transport V H.omega a d t b r s u)
    (six : ∀ u, Parse.Descent.Path V 6 f u → Transport V H.omega a d t b r s u) :
    Transport V H.omega a d t b r s f := by
  intro g _ n mn m mm link v mv w mw fv fw sync
  obtain ⟨wf,wg,h⟩ := c _ _ _ _ link
  have lv := (fits_iff row mv).mp fv
  have lw := (fits_iff row mw).mp fw
  rcases h with ⟨u,l,i,j,k,o,I,J,a₀,b₀,nd⟩|⟨p,q,e,l,r₀⟩|⟨u,l,p,q,x,y,e,h₀,I,J,a₀,b₀⟩|
    ⟨p,q,x,y,e,l,sx,sy,lift,ch⟩
  · obtain ⟨z,_,zi,zj⟩ := sync i a₀.1 j a₀.2.1 a₀.2.2
    obtain ⟨z',_,zk,zo⟩ := sync k b₀.1 o b₀.2.1 b₀.2.2
    rcases nd with ⟨e,h⟩|⟨e,h⟩
    · exact ((node_iff H row e wf mv fv).trans (atom_iff false I lv zi zk)).trans
        ((node_iff H row h wg mw fw).trans (atom_iff false J lw zj zo)).symm
    exact ((node_iff H row e wf mv fv).trans (atom_iff true I lv zi zk)).trans
      ((node_iff H row h wg mw fw).trans (atom_iff true J lw zj zo)).symm
  · rw [node_iff H row e wf mv fv,node_iff H row l wg mw fw]
    exact not_congr (four _ (e.down (i:=0) rfl) _ r₀.1 _ mn _ mm r₀ _ mv _ mw fv fw sync)
  · rw [node_iff H row e wf mv fv,node_iff H row h₀ wg mw fw]
    exact (conj_iff I).trans ((and_congr
      (six _ (e.down (i:=2) (Parse.Descent.below (k:=0) I (.inl rfl) rfl)) _ a₀.1 _ mn _ mm
        a₀ _ mv _ mw fv fw sync)
      (six _ (e.down (i:=2) (Parse.Descent.below (k:=0) I (.inr rfl) rfl)) _ b₀.1 _ mn _ mm
        b₀ _ mv _ mw fv fw sync)).trans (conj_iff J).symm)
  rw [node_iff H row e wf mv fv,node_iff H row l wg mw fw]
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

theorem transport (c : Closed V b r s) (f : U) : Transport V H.omega a d t b r s f := by
  have small : Def V {id} (Transport V H.omega a d t b r s) := by
    unfold Transport R5AdmissibleSemantics.Fits Link Sync
    kp_form
  exact H.descend small (fun _ => step_transport H row c) f

theorem Ren.transfer {R : U → U → Prop} (e : Ren V n m f g R)
    (mv : Mem V v d) (mw : Mem V w d) (lv : Graph.OnDomain V v n) (lw : Graph.OnDomain V w m)
    (agree : ∀ i j, Mem V i n → Mem V j m → R i j → ∃ z, Graph.Entry V v i z ∧ Graph.Entry V w j z) :
    Graph.Entry V t f v ↔ Graph.Entry V t g w := by
  obtain ⟨wf,wg⟩ := e.well
  obtain ⟨_,_,_,c,k,h⟩ := e
  refine transport H row c f _ k.1 _ (wf.root.1 _ H.least.1) _ (wg.root.1 _ H.least.1) k
    _ mv _ mw ((fits_iff row mv).mpr lv) ((fits_iff row mw).mpr lw) ?_
  intro i mi j mj o
  obtain ⟨z,u,l⟩ := agree i j mi mj (h i j ⟨mi,mj,o⟩)
  obtain ⟨_,_,_,rng⟩ := (row.1.1 _).mp mv
  exact ⟨z,rng _ _ u,u,l⟩

/-- 绑定矩阵的末槽 n 对应原赋值的 i 槽。 -/
def Put (V : Relation U) (n m i p q : U) :=
  Ren V m n p q (fun j k => j=k ∨ j=n ∧ k=i)

/-- 从 n 到 m 的提升不读取新增槽。 -/
def Shift (V : Relation U) (n m p q : U) := Ren V m n p q (· = ·)

theorem Put.read (e : Put V n m i p q) (mv : Mem V v d) (mw : Mem V w d)
    (lv : Graph.OnDomain V v n) (lw : Graph.OnDomain V w m) (ap : Val.Append V v x w)
    (u : Graph.Entry V v i x) : Graph.Entry V t p w ↔ Graph.Entry V t q v := by
  apply Ren.transfer H row e mw mv lw lv
  rintro j k _ mk (rfl|⟨rfl,rfl⟩)
  · obtain ⟨z,h,_⟩ := lv.2 _ mk
    exact ⟨z,(app_sub ap).move h,h⟩
  exact ⟨x,(ap.kp_entry H lv).mpr (.inr ⟨rfl,rfl⟩),u⟩

theorem Shift.read (e : Shift V n m p q) (mv : Mem V v d) (mw : Mem V w d)
    (lv : Graph.OnDomain V v n) (lw : Graph.OnDomain V w m) (ap : Val.Append V v x w) :
    Graph.Entry V t p w ↔ Graph.Entry V t q v := by
  apply Ren.transfer H row e mw mv lw lv
  rintro j k _ mk rfl
  obtain ⟨z,h,_⟩ := lv.2 _ mk
  exact ⟨z,(app_sub ap).move h,h⟩

def Replace (V : Relation U) (n f : U) :=
  ∃ i j e p q z, Mem V i n ∧ Mem V j n ∧ EqAt V n e i j ∧
    Ren V n n p q (fun a b => a=b ∨ a=i ∧ b=j) ∧ Imp V n z p q ∧ Imp V n f e z

theorem replace_sound (h : Replace V n f) : TrueLine V a d t g n f := by
  obtain ⟨i,j,e,p,q,z,mi,mj,atom,h,k,l⟩ := h
  intro v mv _ fv
  have lv := (fits_iff row mv).mp fv
  obtain ⟨x,u,_⟩ := lv.2 _ mi
  obtain ⟨y,w,_⟩ := lv.2 _ mj
  obtain ⟨we,r⟩ := eq_iff H row atom mv lv u w
  obtain ⟨wp,wq⟩ := h.well
  rw [imp_iff H row l we (imp_build H k wp wq) mv fv,r,imp_iff H row k wp wq mv fv]
  rintro rfl
  apply (h.transfer H row mv mv lv lv ?_).mp
  rintro a b ma _ (rfl|⟨rfl,rfl⟩)
  · obtain ⟨z,h,_⟩ := lv.2 _ ma
    exact ⟨z,h,h⟩
  exact ⟨_,u,w⟩

end R5TruthLogic
