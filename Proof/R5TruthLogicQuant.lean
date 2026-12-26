import R5TruthLogicRen

/-! 同时处理无守卫、带数域或集合域守卫的量词。守卫自身也可为内部式。 -/
set_option autoImplicit false
namespace R5TruthLogic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second BoundedDef Parse Truth R5AdmissibleSemantics
variable {U : Type} {V : Relation U} {a d t v w n m f g p q i x y z : U} {B C : Option U}

def Gate (V : Relation U) (n : U) (B : Option U) (f p : U) : Prop :=
  match B with
  | none => f=p
  | some b => Well V b n ∧ AndAt V n f b p

def Guard (V : Relation U) (n : U) (B : Option U) (f p : U) : Prop :=
  match B with
  | none => f=p
  | some b => Well V b n ∧ Imp V n f b p

def Allows (V : Relation U) (t v : U) (B : Option U) : Prop :=
  match B with
  | none => True
  | some b => Graph.Entry V t b v

def GuardPut (V : Relation U) (n m i : U) (B C : Option U) : Prop :=
  match B,C with
  | none,none => True
  | some b,some c => Put V n m i b c
  | _,_ => False

def Ex (V : Relation U) (n m : U) (B : Option U) (f p : U) :=
  Check.Succ V n m ∧ ∃ u, Node V f n 4 u ∧ Gate V m B u p

def All (V : Relation U) (n m : U) (B : Option U) (f p : U) :=
  ∃ u z, Node V f n 2 u ∧ Ex V n m B u z ∧ Node V z m 2 p

theorem All.succ (h : All V n m B f p) : Check.Succ V n m := by
  obtain ⟨_,_,_,ex,_⟩ := h
  exact ex.1

variable (H : Core V) (row : RowTest V a d t)
include H row

theorem Gate.eval (h : Gate V n B f p) (wp : Well V p n) (mv : Mem V v d)
    (fv : R5AdmissibleSemantics.Fits V a v n) :
    Well V f n ∧ (Graph.Entry V t f v ↔ Allows V t v B ∧ Graph.Entry V t p v) := by
  cases B with
  | none =>
    change f=p at h
    subst f
    exact ⟨wp,⟨fun e => ⟨trivial,e⟩,And.right⟩⟩
  | some b =>
    have wf := and_build H h.2 h.1 wp
    exact ⟨wf,and_iff H row h.2 wf mv fv⟩

theorem Guard.prove (h : Guard V n B f p) (wp : Well V p n) (mv : Mem V v d)
    (fv : R5AdmissibleSemantics.Fits V a v n)
    (u : Allows V t v B → Graph.Entry V t p v) : Graph.Entry V t f v := by
  cases B with
  | none =>
    change f=p at h
    subst f
    exact u trivial
  | some b => exact (imp_iff H row h.2 h.1 wp mv fv).mpr u

omit row in
theorem Ex.well (h : Ex V n m B f p) (fin : FiniteOrd V n) (wp : Well V p m) : Well V f n := by
  obtain ⟨s,u,e,k⟩ := h
  apply kp_well_ex H fin e s
  cases B with
  | none => exact (show u=p from k).symm ▸ wp
  | some b => exact and_build H k.2 k.1 wp

omit row in
theorem All.well (h : All V n m B f p) (fin : FiniteOrd V n) (wp : Well V p m) : Well V f n := by
  obtain ⟨u,z,e,k,l⟩ := h
  exact kp_well_not H fin e (k.well H fin (kp_well_not H wp.root.1 l wp))

theorem Ex.eval (h : Ex V n m B f p) (wp : Well V p m) (mv : Mem V v d)
    (lv : Graph.OnDomain V v n) : Graph.Entry V t f v ↔
    ∃ x w, Mem V x a ∧ Mem V w d ∧ Val.Append V v x w ∧ Allows V t w B ∧ Graph.Entry V t p w := by
  obtain ⟨_,fin,len,_⟩ := (row.1.1 _).mp mv
  obtain rfl := H.same_length lv len
  have wf := h.well H fin wp
  obtain ⟨s,u,e,k⟩ := h
  rw [node_iff H row e wf mv ((fits_iff row mv).mpr lv)]
  change SomeValue V a d t u v ↔ _
  refine exists_congr fun x => exists_congr fun w => and_congr_right fun _ => and_congr_right fun mw =>
    and_congr_right fun ap => ?_
  exact (k.eval H row wp mw ((fits_iff row mw).mpr (kp_push_length H row mw lv s ap))).2

theorem All.use (h : All V n m B f p) (wp : Well V p m) (mv : Mem V v d)
    (lv : Graph.OnDomain V v n) (mx : Mem V x a) (mw : Mem V w d) (ap : Val.Append V v x w)
    (u : Allows V t w B) (e : Graph.Entry V t f v) : Graph.Entry V t p w := by
  obtain ⟨g,z,k,l,r⟩ := h
  have neg : ¬ Graph.Entry V t g v := at_node H row k e
  have wz := kp_well_not H wp.root.1 r wp
  have fw := (fits_iff row mw).mpr (kp_push_length H row mw lv l.1 ap)
  by_contra np
  exact neg ((l.eval H row wz mv lv).mpr ⟨x,w,mx,mw,ap,u,(node_iff H row r wz mw fw).mpr np⟩)

variable [Nonempty U]

theorem GuardPut.read (h : GuardPut V n m i B C) (mv : Mem V v d) (mw : Mem V w d)
    (lv : Graph.OnDomain V v n) (lw : Graph.OnDomain V w m) (ap : Val.Append V v x w)
    (u : Graph.Entry V v i x) (k : Allows V t v C) : Allows V t w B := by
  cases B <;> cases C
  · trivial
  · contradiction
  · contradiction
  exact (Put.read H row h mv mw lv lw ap u).mpr k

end R5TruthLogic
