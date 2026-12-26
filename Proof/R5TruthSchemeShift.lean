import R5UpperTruthBind

/-! 在槽 h 插入一个值。证书用两张内部树之间的边表表示，允许非标准深度。 -/
set_option autoImplicit false
namespace R5TruthScheme
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef Parse Truth R5AdmissibleSemantics R5UpperTruth
variable {U : Type} {V : Relation U} {a d t h n m i j k l f g r b v w x y z : U}

def Slot (V : Relation U) (h i j : U) :=
  (Mem V i h ∧ i=j) ∨ (¬Mem V i h ∧ Check.Succ V i j)

def Mapped (V : Relation U) (ω a h v w : U) :=
  ∀i, Mem V i ω → ∀j, Mem V j ω → Slot V h i j →
    ∀x, Mem V x a → Graph.Entry V v i x → Graph.Entry V w j x

def Link (V : Relation U) (b r f g : U) := Mem V g b ∧ Graph.Entry V r f g

/-- 只检验节点、配对、元数与槽号。子链接必须保持相应元数。 -/
inductive Step (V : Relation U) (h b r f g n m : U) : Prop where
  | atom {p q i j k l} (c : Bool) :
      Node V f n (if c then 1 else 0) p → Node V g m (if c then 1 else 0) q →
      Graph.Pair V p i j → Graph.Pair V q k l → Mem V i n → Mem V j n → Mem V k m → Mem V l m →
      Slot V h i k → Slot V h j l → Step V h b r f g n m
  | neg {p q} : Node V f n 2 p → Node V g m 2 q → Link V b r p q →
      Well V p n → Well V q m → Step V h b r f g n m
  | conj {p q i j k l} : Node V f n 3 p → Node V g m 3 q →
      Graph.Pair V p i j → Graph.Pair V q k l → Link V b r i k → Link V b r j l →
      Well V i n → Well V j n → Well V k m → Well V l m → Step V h b r f g n m
  | ex {p q i j} : Node V f n 4 p → Node V g m 4 q →
      Check.Succ V n i → Check.Succ V m j → Slot V h n m → Link V b r p q →
      Well V p i → Well V q j → Step V h b r f g n m

def Shift (V : Relation U) (h f g : U) := ∃b r, Link V b r f g ∧
  ∀p q, Link V b r p q → ∃n m, Well V p n ∧ Well V q m ∧ Step V h b r p q n m

variable (H : Core V) (R : RowTest V a d t)
include H

theorem unique (s : Slot V h i j) (u : Slot V h i k) : j=k := by
  rcases s with ⟨p,rfl⟩|⟨p,l⟩ <;> rcases u with ⟨q,rfl⟩|⟨q,m⟩
  · rfl
  · exact (q p).elim
  · exact (p q).elim
  exact H.ext _ _ fun y => (l y).trans (m y).symm

theorem Mapped.push (e : Mapped V H.omega a h v w) (s : Slot V h n m)
    (lv : Graph.OnDomain V v n) (lw : Graph.OnDomain V w m)
    (p : Val.Append V v x y) (q : Val.Append V w x z) : Mapped V H.omega a h y z := by
  intro i mi j mj u k mk t
  rw [q.kp_entry H lw]
  rcases (p.kp_entry H lv).mp t with t|⟨rfl,rfl⟩
  · exact .inl (e i mi j mj u k mk t)
  exact .inr ⟨unique H u s,rfl⟩

theorem Mapped.insert (lv : Graph.OnDomain V v h) (lw : Graph.OnDomain V w m)
    (p : Val.Append V v x y) (q : Val.Append V v k w) (u : Val.Append V w x z) :
    Mapped V H.omega a h y z := by
  have s : Slot V h h m := .inr ⟨fun l => H.kp.asymmetric l l,H.append_length q lv lw⟩
  refine Mapped.push H ?_ s lv lw p u
  intro i _ j _ l t _ b
  obtain rfl := unique H (show Slot V h i i from .inl ⟨lv.domain b,rfl⟩) l
  exact (app_sub q).move b

def Ar (V : Relation U) (f n : U) := ∃s, Mem V s f ∧ ∃b, Mem V b s ∧ Graph.Pair V f n b

omit H in
theorem ar (wf : Well V f n) : Ar V f n := by
  obtain ⟨b,p⟩ := wf.1
  obtain ⟨s,u,v⟩ := p.coords.mpr (.inr rfl)
  exact ⟨s,u,b,v,p⟩

omit H in
theorem ar_eq (c : Ar V f n) (wf : Well V f m) : n=m := by
  obtain ⟨_,_,_,_,p⟩ := c
  exact (p.injective wf.1.choose_spec).1

def Transfer (V : Relation U) (ω a d t h b r f : U) :=
  ∀g, Mem V g b → Graph.Entry V r f g → ∀n, Mem V n ω → ∀m, Mem V m ω →
    Ar V f n → Ar V g m → ∀v, Mem V v d → ∀w, Mem V w d →
    R5AdmissibleSemantics.Fits V a v n → R5AdmissibleSemantics.Fits V a w m →
    Mapped V ω a h v w → (Graph.Entry V t f v ↔ Graph.Entry V t g w)

include R
variable [Nonempty U]

theorem shift_iff (sh : Shift V h f g) (wf : Well V f n) (wg : Well V g m)
    (mv : Mem V v d) (mw : Mem V w d) (lv : Graph.OnDomain V v n) (lw : Graph.OnDomain V w m)
    (e : Mapped V H.omega a h v w) : Graph.Entry V t f v ↔ Graph.Entry V t g w := by
  obtain ⟨b,r,root,step⟩ := sh
  have small : Def V {id} (Transfer V H.omega a d t h b r) := by
    unfold Transfer Ar R5AdmissibleSemantics.Fits Mapped Slot
    kp_form
  have fin {x y} (w : Well V x y) := w.root.1 _ H.least.1
  refine H.descend small ?_ f g root.1 root.2 n (fin wf) m (fin wg) (ar wf) (ar wg)
    v mv w mw ((fits_iff R mv).mpr lv) ((fits_iff R mw).mpr lw) e
  intro F four six G j u N nω M mω an am A ma B mb fa fb eq
  obtain ⟨N',M',p,q,c⟩ := step F G ⟨j,u⟩
  have un := ar_eq an p
  have um := ar_eq am q
  subst N' M'
  have va := (fits_iff R ma).mp fa
  have vb := (fits_iff R mb).mp fb
  have atom {i k} (l : Mem V i N) (r : Mem V k M) (s : Slot V h i k) :
      ∃x, Graph.Entry V A i x ∧ Graph.Entry V B k x := by
    obtain ⟨x,mx,t⟩ := fa.1 _ l
    exact ⟨_,t,eq i (H.ord.1 _ nω _ l) k (H.ord.1 _ mω _ r) s x mx t⟩
  cases c with
  | atom c l r o z i j k m s t =>
    obtain ⟨x,xx,x'⟩ := atom i k s
    obtain ⟨y,yy,y'⟩ := atom j m t
    cases c <;> rw [node_iff H R l p ma fa,node_iff H R r q mb fb]
    · exact (atom_iff false o va xx yy).trans (atom_iff false z vb x' y').symm
    exact (atom_iff true o va xx yy).trans (atom_iff true z vb x' y').symm
  | neg l r k c d =>
    rw [node_iff H R l p ma fa,node_iff H R r q mb fb]
    exact not_congr (four _ (l.down (i:=0) rfl) _ k.1 k.2 N nω M mω (ar c) (ar d) A ma B mb fa fb eq)
  | conj l r o z k e c d a' b' =>
    rw [node_iff H R l p ma fa,node_iff H R r q mb fb]
    exact (conj_iff o).trans ((and_congr
      (six _ (l.down (i:=2) (Parse.Descent.below (k:=0) o (.inl rfl) rfl))
        _ k.1 k.2 N nω M mω (ar c) (ar a') A ma B mb fa fb eq)
      (six _ (l.down (i:=2) (Parse.Descent.below (k:=0) o (.inr rfl) rfl))
        _ e.1 e.2 N nω M mω (ar d) (ar b') A ma B mb fa fb eq)).trans (conj_iff z).symm)
  | @ex P Q i j l r s u k e c d' =>
    rw [node_iff H R l p ma fa,node_iff H R r q mb fb]
    have ih := four _ (l.down (i:=0) rfl) _ e.1 e.2 i (fin c) j (fin d') (ar c) (ar d')
    change SomeValue V a d t P A ↔ SomeValue V a d t Q B
    constructor
    · rintro ⟨x,y,mx,my,ap,v⟩
      obtain ⟨z,mz,aq⟩ := R.1.2.2 _ mb _ mx
      exact ⟨x,z,mx,mz,aq,(ih y my z mz ((fits_iff R my).mpr (kp_push_length H R my va s ap))
        ((fits_iff R mz).mpr (kp_push_length H R mz vb u aq)) (Mapped.push H eq k va vb ap aq)).mp v⟩
    rintro ⟨x,z,mx,mz,aq,v⟩
    obtain ⟨y,my,ap⟩ := R.1.2.2 _ ma _ mx
    exact ⟨x,y,mx,my,ap,(ih y my z mz ((fits_iff R my).mpr (kp_push_length H R my va s ap))
      ((fits_iff R mz).mpr (kp_push_length H R mz vb u aq)) (Mapped.push H eq k va vb ap aq)).mpr v⟩

end R5TruthScheme
