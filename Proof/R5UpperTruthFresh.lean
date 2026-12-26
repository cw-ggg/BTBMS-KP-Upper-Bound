import R5UpperTruthSyntax

/-! 内部任意矩阵在未使用的两个槽上换值，真值不变。 -/
set_option autoImplicit false
namespace R5UpperTruth
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef Parse Truth R5AdmissibleSemantics
variable {U : Type} {V : Relation U} {a b d t j k v w n f p x z : U}

def Fresh (V : Relation U) (b j k : U) :=
  ∀f, Mem V f b → ∀n p, (Node V f n 0 p ∨ Node V f n 1 p) →
    ∀i l, Graph.Pair V p i l → i≠j ∧ i≠k ∧ l≠j ∧ l≠k

def Agree (V : Relation U) (ω a j k v w : U) :=
  ∀i, Mem V i ω → i≠j → i≠k → ∀x, Mem V x a → (Graph.Entry V v i x ↔ Graph.Entry V w i x)

def Stable (V : Relation U) (ω a d t j k f : U) :=
  ∀v, Mem V v d → ∀w, Mem V w d → ∀n, Mem V n ω → R5AdmissibleSemantics.Fits V a v n → R5AdmissibleSemantics.Fits V a w n →
    Agree V ω a j k v w → (Graph.Entry V t f v ↔ Graph.Entry V t f w)

variable (H : Core V) (r : RowTest V a d t)
include H

theorem Agree.append {u y q : U} (h : Agree V H.omega a j k v w)
    (lv : Graph.OnDomain V v n) (lw : Graph.OnDomain V w n)
    (pu : Val.Append V v x u) (pq : Val.Append V w y q) (eq : x=y ∨ n=j ∨ n=k) :
    Agree V H.omega a j k u q := by
  intro i m mj mk z mz
  rw [pu.kp_entry H lv,pq.kp_entry H lw,h i m mj mk z mz]
  rcases eq with rfl|rfl|rfl
  · rfl
  · simp only [mj,false_and]
  simp only [mk,false_and]

include r
variable [Nonempty U]

theorem move (fresh : Fresh V b j k) (l : Mem V f b) (good : Good V b f)
    (four : ∀u, Mem V u b → Parse.Descent.Path V 4 f u → Stable V H.omega a d t j k u)
    (six : ∀u, Mem V u b → Parse.Descent.Path V 6 f u → Stable V H.omega a d t j k u)
    (mv : Mem V v d) (mw : Mem V w d) (mn : Mem V n H.omega) (fv : R5AdmissibleSemantics.Fits V a v n)
    (fw : R5AdmissibleSemantics.Fits V a w n) (u : Agree V H.omega a j k v w) (ans : Graph.Entry V t f v) :
    Graph.Entry V t f w := by
  have gv := (fits_iff r mv).mp fv
  have gw := (fits_iff r mw).mp fw
  obtain ⟨m,h⟩ := r.admits ans
  obtain rfl := H.same_length gv h.2.1
  obtain ⟨p,q⟩ := (r.2.2 _ _ _ h).mp ans
  refine (r.2.2 _ _ _ ⟨mw,gw,h.2.2⟩).mpr ⟨p,?_⟩
  have atom (c : Bool) (nd : Node V f n 0 p ∨ Node V f n 1 p) (s : Atom V c p v) :
      Atom V c p w := by
    obtain ⟨i,m,x,y,o,e,g,t⟩ := s
    obtain ⟨a₁,a₂,b₁,b₂⟩ := fresh _ l _ _ nd _ _ o
    obtain ⟨_,_,_,rng⟩ := (r.1.1 _).mp mv
    exact ⟨i,m,x,y,o,(u i (H.ord.1 _ mn _ (gv.domain e)) a₁ a₂ _ (rng _ _ e)).mp e,
      (u m (H.ord.1 _ mn _ (gv.domain g)) b₁ b₂ _ (rng _ _ g)).mp g,t⟩
  rcases q with ⟨N,T⟩|⟨N,T⟩|⟨N,T⟩|⟨N,x,y,P,X,Y⟩|⟨N,x,z,mx,mz,ap,T⟩
  · exact .inl ⟨N,atom false (.inl N) T⟩
  · exact .inr (.inl ⟨N,atom true (.inr N) T⟩)
  · have child : Child V b n p := good.kp_args H N
    exact .inr (.inr (.inl ⟨N,mt (four _ child.1 (N.down (i:=0) rfl) v mv w mw n mn fv fw u).mpr T⟩))
  · have fork : Fork V b n p := good.kp_args H N
    obtain ⟨_,_,Q,c,e⟩ := fork
    obtain ⟨rfl,rfl⟩ := P.injective Q
    exact .inr (.inr (.inr (.inl ⟨N,_,_,P,
      (six _ c.1 (N.down (i:=2) (Parse.Descent.below (k:=0) P (.inl rfl) rfl)) v mv w mw n mn fv fw u).mp X,
      (six _ e.1 (N.down (i:=2) (Parse.Descent.below (k:=0) P (.inr rfl) rfl)) v mv w mw n mn fv fw u).mp Y⟩)))
  have quant : Quant V b n p := good.kp_args H N
  obtain ⟨_,_,c,_⟩ := quant
  obtain ⟨y,my,ay⟩ := r.1.2.2 w mw x mx
  obtain ⟨i,mi,s⟩ := H.least.1.2 _ mn
  have sz := (fits_iff r mz).mpr (kp_push_length H r mz gv s ap)
  have sy := (fits_iff r my).mpr (kp_push_length H r my gw s ay)
  have uy := Agree.append H u gv gw ap ay (.inl rfl)
  exact .inr (.inr (.inr (.inr ⟨N,x,y,mx,my,ay,
    (four _ c (N.down (i:=0) rfl) z mz y my i mi sz sy uy).mp T⟩)))

theorem stable (fresh : Fresh V b j k) (tr : Tree V b) (l : Mem V f b) :
    Stable V H.omega a d t j k f := by
  have small : Def V {id} (fun x => Mem V x b → Stable V H.omega a d t j k x) := by
    unfold Stable R5AdmissibleSemantics.Fits Agree
    kp_form
  refine H.descend small ?_ _ l
  intro x four six m v mv w mw n mn fv fw u
  have rev : Agree V H.omega a j k w v := fun i a b c z d => (u i a b c z d).symm
  have h {v w n : U} := move (v:=v) (w:=w) (n:=n) H r fresh m (tr x m) (fun _ a b => four _ b a) (fun _ a b => six _ b a)
  exact ⟨h mv mw mn fv fw u,h mw mv mn fw fv rev⟩

end R5UpperTruth
