import R5TruthLogicRen

/-! 从两棵良构树和内部翻译对应关系，抽取改名证书。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5TruthLogic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second BoundedDef Parse Truth R5AdmissibleSemantics
variable {U : Type} {V : Relation U} {n m f g i j k l u v b d e s r : U}
  {P S R : U → U → Prop}

def BinaryDef (V : Relation U) (P : U → U → Prop) :=
  D1 V (up {id} id) (fun z : U × U => P z.1 z.2)

/-- P 对应译后子式，S 对应槽。只核对子式间的直接连接。 -/
def Aligned (V : Relation U) (P S : U → U → Prop) (n m f g : U) :=
  (∃ u v i j k l, Graph.Pair V u i k ∧ Graph.Pair V v j l ∧ S i j ∧ S k l ∧
    ((Node V f n 0 u ∧ Node V g m 0 v) ∨ (Node V f n 1 u ∧ Node V g m 1 v))) ∨
  (∃ p q, Node V f n 2 p ∧ Node V g m 2 q ∧ P p q) ∨
  (∃ u v p q x y, Node V f n 3 u ∧ Node V g m 3 v ∧ Graph.Pair V u p x ∧ Graph.Pair V v q y ∧
    P p q ∧ P x y) ∨
  (∃ p q, Node V f n 4 p ∧ Node V g m 4 q ∧ P p q ∧
    ∀ i j, (Mem V i n ∨ i=n) → (Mem V j m ∨ j=m) → S i j →
      (Mem V i n ∧ Mem V j m) ∨ i=n ∧ j=m)

variable [Nonempty U] (H : Core V)
include H

theorem Ren.of_alignment (wf : Well V f n) (wg : Well V g m)
    (pd : BinaryDef V P) (sd : BinaryDef V S) (pair : P f g)
    (root : ∀ i j, Mem V i n → Mem V j m → S i j → R i j)
    (localStep : ∀ p q x y, Well V p x → Well V q y → P p q → Aligned V P S x y p q) :
    Ren V n m f g R := by
  obtain ⟨af,d,mf,df⟩ := wf
  obtain ⟨ag,e,mg,dg⟩ := wg
  obtain ⟨r,hr⟩ := H.kp.relation d e (R:=P) pd
  obtain ⟨s,hs⟩ := H.kp.relation H.omega H.omega (R:=S) sd
  obtain ⟨b,safe,_,md,me,_⟩ := H.ready d e r
  have payload {z t a} (mz : Mem V z b) (p : Graph.Pair V z t a) : Mem V a b := by
    obtain ⟨w,mw,k⟩ := p.coords.mpr (.inr rfl)
    exact safe.1 _ (safe.1 _ mz _ mw) _ k
  have link {p q x y} (cx : Child V d x p) (cy : Child V e y q) (k : P p q) :
      Link V b r x y p q := by
    obtain ⟨mp,u,pu⟩ := cx
    obtain ⟨mq,v,qv⟩ := cy
    have t := safe.1 _ me _ mq
    exact ⟨t,(hr _ _).mpr ⟨mp,mq,k⟩,⟨u,payload (safe.1 _ md _ mp) pu,pu⟩,⟨v,payload t qv,qv⟩⟩
  refine ⟨b,r,s,?_,link ⟨mf,af⟩ ⟨mg,ag⟩ pair,fun i j h => root i j h.1 h.2.1 ((hs _ _).mp h.2.2).2.2⟩
  rintro x y p q ⟨_,a,⟨_,_,ap⟩,⟨_,_,aq⟩⟩
  obtain ⟨mp,mq,k⟩ := (hr p q).mp a
  have wp : Well V p x := ⟨⟨_,ap⟩,d,mp,df⟩
  have wq : Well V q y := ⟨⟨_,aq⟩,e,mq,dg⟩
  refine ⟨wp,wq,?_⟩
  have slot {i j} (mi : Mem V i x) (mj : Mem V j y) (u : S i j) : Slot V s x y i j :=
    ⟨mi,mj,(hs _ _).mpr ⟨H.ord.1 _ (wp.root.1 _ H.least.1) _ mi,
      H.ord.1 _ (wq.root.1 _ H.least.1) _ mj,u⟩⟩
  have left := df _ mp
  have right := dg _ mq
  rcases localStep p q x y wp wq k with ⟨u,v,i,j,k,l,o,t,z,w,nd⟩|⟨u,v,o,t,z⟩|
      ⟨u,v,i,j,k,l,o,t,z,w,c,h⟩|⟨u,v,o,t,z,w⟩
  · have lp : Parse.Leaf V x u := by rcases nd with h|h <;> exact left.kp_args H h.1
    have lq : Parse.Leaf V y v := by rcases nd with h|h <;> exact right.kp_args H h.2
    obtain ⟨_,_,a,mi,mk⟩ := lp
    obtain ⟨_,_,b,mj,ml⟩ := lq
    obtain ⟨rfl,rfl⟩ := o.injective a
    obtain ⟨rfl,rfl⟩ := t.injective b
    exact .inl ⟨_,_,_,_,_,_,o,t,slot mi mj z,slot mk ml w,nd⟩
  · exact .inr (.inl ⟨u,v,o,t,link (left.kp_args H o) (right.kp_args H t) z⟩)
  · obtain ⟨_,_,a,mi,mk⟩ := (show Fork V d x u from left.kp_args H o)
    obtain ⟨_,_,b,mj,ml⟩ := (show Fork V e y v from right.kp_args H t)
    obtain ⟨rfl,rfl⟩ := z.injective a
    obtain ⟨rfl,rfl⟩ := w.injective b
    exact .inr (.inr (.inl ⟨_,_,_,_,_,_,o,t,z,w,link mi mj c,link mk ml h⟩))
  obtain ⟨x',sx,cu⟩ := (show Quant V d x u from left.kp_args H o)
  obtain ⟨y',sy,cv⟩ := (show Quant V e y v from right.kp_args H t)
  refine .inr (.inr (.inr ⟨u,v,x',y',o,t,sx,sy,?_,link cu cv z⟩))
  intro i j h
  have z := ((hs _ _).mp h.2.2).2.2
  exact (w i j ((sx _).mp h.1) ((sy _).mp h.2.1) z).imp_left fun a => slot a.1 a.2 z

/-- 同一个行号可包含子式位置和变量环境。图只须在使用的配对处有值。 -/
def Paired (V : Relation U) (d l r p q : U) :=
  ∃ i, Mem V i d ∧ Graph.Entry V l i p ∧ Graph.Entry V r i q

theorem Ren.of_rows (wf : Well V f n) (wg : Well V g m) (pair : Paired V d l r f g)
    (root : ∀ i j, Mem V i n → Mem V j m → Graph.Entry V s i j → R i j)
    (localStep : ∀ i, Mem V i d → ∀ p q x y, Graph.Entry V l i p → Graph.Entry V r i q →
      Well V p x → Well V q y → Aligned V (Paired V d l r) (Graph.Entry V s) x y p q) :
    Ren V n m f g R := by
  apply Ren.of_alignment H wf wg (P:=Paired V d l r) (S:=Graph.Entry V s)
    (D1.bounded (by unfold Paired; kp_form)) (D1.bounded (by kp_form)) pair root
  rintro p q x y wp wq ⟨i,mi,a,b⟩
  exact localStep i mi p q x y a b wp wq

/-- 左树比右树多一个槽。i 是消去的末槽在右树中的实参，none 表示禁读该槽。 -/
def Offset (V : Relation U) (n : U) (i : Option U) (a b : U) :=
  (Mem V b n ∧ (a=b ∨ a=n ∧ i=some b)) ∨ (¬Mem V b n ∧ Check.Succ V b a)

omit H in
theorem offset_def (n : U) (i : Option U) : BinaryDef V (Offset V n i) := by
  cases i with
  | none =>
    apply D1.bounded
    simp only [Offset,reduceCtorEq,and_false,or_false]
    kp_form
  | some z =>
    apply D1.bounded
    simp only [Offset,Option.some.injEq]
    kp_form

/- 量词处若右元数 y 含根前缀 n，且左元数为 y+1，Offset 自动保持新槽。 -/
omit [Nonempty U] in
theorem offset_lift {x y : U} {arg : Option U} (h : Sub V n y) (succ : Check.Succ V y x)
    (hn : n=y ∨ Mem V n y) (a b : U) (ha : Mem V a x ∨ a=x) (hb : Mem V b y ∨ b=y)
    (k : Offset V n arg a b) : (Mem V a x ∧ Mem V b y) ∨ a=x ∧ b=y := by
  rcases k with ⟨u,rfl|⟨rfl,_⟩⟩|⟨_,z⟩
  · exact .inl ⟨(succ _).mpr (.inl (h _ u)),h _ u⟩
  · exact .inl ⟨(succ _).mpr (Or.symm hn),h _ u⟩
  rcases ha with ma|rfl
  · rcases hb with mb|rfl
    · exact .inl ⟨ma,mb⟩
    exact .inr ⟨H.kp.same_succ z succ,rfl⟩
  exact .inr ⟨rfl,H.kp.same_pred z succ⟩

theorem Put.of_alignment (wf : Well V f m) (wg : Well V g n) (pd : BinaryDef V P) (pair : P f g)
    (step : ∀ p q x y, Well V p x → Well V q y → P p q → Aligned V P (Offset V n (some i)) x y p q) :
    Put V n m i f g := by
  apply Ren.of_alignment H wf wg pd (offset_def n (some i)) pair _ step
  rintro a b _ mb (⟨_,eq|⟨rfl,k⟩⟩|⟨no,_⟩)
  · exact .inl eq
  · exact .inr ⟨rfl,(Option.some.inj k).symm⟩
  exact (no mb).elim

theorem Shift.of_alignment (wf : Well V f m) (wg : Well V g n) (pd : BinaryDef V P) (pair : P f g)
    (step : ∀ p q x y, Well V p x → Well V q y → P p q → Aligned V P (Offset V n none) x y p q) :
    Shift V n m f g := by
  apply Ren.of_alignment H wf wg pd (offset_def n none) pair _ step
  rintro a b _ mb (⟨_,eq|⟨_,k⟩⟩|⟨no,_⟩)
  · exact eq
  · contradiction
  exact (no mb).elim

end R5TruthLogic
