import R5AdmissibleModelLayer

/-! 对原程序的实际数域取集合图。只在声明域内要求比较成立。 -/
namespace R5AdmissibleModel
open GapStudy.Separation GapStudy.ThreeSort.Arithmetic
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA.Second Function BoundedDef Parse
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {d r a : U}

/-- 只给程序号，允许域为空或为真子集。 -/
structure Program where
  dom : Option ℕ
  rel : ℕ

def ofDeclared (Q : Declared.Order) : Program := ⟨Q.dom,Q.rel⟩

def InternalWO (H : HeadData V) (Q : Program) :=
  IsStrictTotalOrder {x // Descent.inside (Eliminate.relation H) Q.dom x}
    (fun x y => Eliminate.relation H Q.rel x.val y.val) ∧
  Descent.OnDomain (Eliminate.relation H) (Reals V) Q.dom Q.rel

structure ReadsOrder (H : HeadData V) (Q : Program) (d r : U) : Prop where
  sub : Sub V d H.omega
  dom : ∀ x : Reduct.Num V, Mem V x.val d ↔ Descent.inside (Eliminate.relation H) Q.dom x
  rel : ∀ x y : Reduct.Num V, Graph.Entry V r x.val y.val ↔
    Descent.restrict (Eliminate.relation H) Q.dom Q.rel x y

theorem graph (H : HeadData V) (k : ℕ) : ∃ r, ∀ x y : Reduct.Num V,
    Graph.Entry V r x.val y.val ↔ Eliminate.relation H k x y := by
  obtain ⟨g,h⟩ := TestGraphs.relation H.model (BareRun.formula k) (NatPlus.wObj H)
  refine ⟨g.val,fun x y => (Image.entry_part H g (OldInduction.old H x)
    (OldInduction.old H y)).symm.trans ?_⟩
  rw [h,and_iff_right (NatPlus.mem H x),and_iff_right (NatPlus.mem H y)]
  rfl

theorem domain [Nonempty U] (M : KP V) (H : HeadData V) (q : Option ℕ) :
    ∃ d, Sub V d H.omega ∧ ∀ x : Reduct.Num V,
      Mem V x.val d ↔ Descent.inside (Eliminate.relation H) q x := by
  cases q with
  | none => exact ⟨H.omega,fun _ h => h,fun x => iff_true_intro ((H.numbers _).mp x.property)⟩
  | some k =>
    obtain ⟨r,g⟩ := graph H k
    obtain ⟨d,e⟩ := M.separate H.omega (P:=fun x => Graph.Entry V r x x) (by kp_form)
    exact ⟨d,fun _ h => ((e _).mp h).1,fun x => (e x.val).trans
      ((and_iff_right ((H.numbers _).mp x.property)).trans (g x x))⟩

theorem read_order [Nonempty U] (M : KP V) (H : HeadData V) (Q : Program) :
    ∃ d r, ReadsOrder H Q d r := by
  obtain ⟨d,s,e⟩ := domain M H Q.dom
  obtain ⟨g,h⟩ := graph H Q.rel
  obtain ⟨r,t⟩ := M.relation d d (R:=Graph.Entry V g) (D1.bounded (by kp_form))
  exact ⟨d,r,s,e,fun x y => (t x.val y.val).trans
    (and_congr (e x) (and_congr (e y) (h x y)))⟩

namespace ReadsOrder
variable {H : HeadData V} {Q : Program} (k : ReadsOrder H Q d r)

include k

theorem linear (lin : (IsStrictTotalOrder {x // Descent.inside (Eliminate.relation H) Q.dom x}
    (fun x y => Eliminate.relation H Q.rel x.val y.val))) : Linear V d r := by
  let X := fun x (h : Mem V x d) => (⟨x,(H.numbers _).mpr (k.sub _ h)⟩ : Reduct.Num V)
  let Y := fun x (h : Mem V x d) =>
    (⟨X x h,(k.dom _).mp h⟩ : {x // Descent.inside (Eliminate.relation H) Q.dom x})
  constructor
  · intro x h p
    exact lin.irrefl (Y x h) (((k.rel (X x h) (X x h)).mp p).2.2)
  · intro x y z hx hy hz p q
    refine (k.rel (X x hx) (X z hz)).mpr ⟨(Y x hx).property,(Y z hz).property,?_⟩
    exact lin.trans (Y x hx) (Y y hy) (Y z hz)
      ((k.rel (X x hx) (X y hy)).mp p).2.2 ((k.rel (X y hy) (X z hz)).mp q).2.2
  intro x y hx hy
  by_cases p : Graph.Entry V r x y
  · exact .inl p
  by_cases q : Graph.Entry V r y x
  · exact .inr (.inr q)
  have eq := lin.trichotomous (Y x hx) (Y y hy)
    (fun u => p ((k.rel _ _).mpr ⟨(Y x hx).property,(Y y hy).property,u⟩))
    (fun u => q ((k.rel _ _).mpr ⟨(Y y hy).property,(Y x hx).property,u⟩))
  exact .inr (.inl (congrArg (fun i => i.val.val) eq))

theorem least [Nonempty U] (M : KP V)
    (wo : Descent.OnDomain (Eliminate.relation H) (Reals V) Q.dom Q.rel) :
    HasLeast V d r := by
  letI := GapStudy.Joint.Old.numbers H
  have m := Bare.Reglue.arithmetic H
  have minimum := Readback.minima m ((Descent.restrict_iff m _ _).mpr wo)
  rintro b ⟨x,hx,bx⟩
  obtain ⟨s,e⟩ := M.separate d (Def.mem ident (.const b))
  have real : RealObj V s := fun _ h => (H.numbers _).mpr (k.sub _ ((e _).mp h).1)
  let X : Reduct.Num V := ⟨x,(H.numbers _).mpr (k.sub _ hx)⟩
  obtain ⟨y,hy,small⟩ := minimum (Reduct.read V s) ⟨s,real,rfl⟩ ⟨X,(e _).mpr ⟨hx,bx⟩⟩
  obtain ⟨i,j⟩ := (e y.val).mp hy
  refine ⟨y.val,i,j,?_⟩
  intro z hz bz lt
  let Z : Reduct.Num V := ⟨z,(H.numbers _).mpr (k.sub _ hz)⟩
  exact small Z ((k.rel Z y).mp lt) ((e _).mpr ⟨hz,bz⟩)

/-- 从序同构直接读回良序性。对环境任意实数只需一次分离和取最小元。 -/
theorem internalWO [Nonempty U] (M : KP V) {b g : U} (h : Rank V d r b g) :
    InternalWO H Q := by
  let X := {x // Descent.inside (Eliminate.relation H) Q.dom x}
  have value (x : X) : ∃ i, Graph.Entry V g x.val.val i := by
    obtain ⟨i,p,_⟩ := h.2.1.1.2 _ ((k.dom x.val).mpr x.property)
    exact ⟨i,p⟩
  have ord (x : X) {i} (u : Graph.Entry V g x.val.val i) :=
    PairLex.member_ord h.1 ((h.2.1.2 i).mpr ⟨_,u⟩)
  have edge (x y : X) {i j} (u : Graph.Entry V g x.val.val i) (v : Graph.Entry V g y.val.val j) :
      Eliminate.relation H Q.rel x.val y.val ↔ Mem V i j := by
    have e : Eliminate.relation H Q.rel x.val y.val ↔ Graph.Entry V r x.val.val y.val.val :=
      ⟨fun t => (k.rel _ _).mpr ⟨x.property,y.property,t⟩,fun t => ((k.rel _ _).mp t).2.2⟩
    exact e.trans (h.2.2 _ _ _ _ u v).2
  constructor
  · refine { irrefl := ?_, trans := ?_, trichotomous := ?_ }
    · intro x y p q
      obtain ⟨_,u⟩ := value x
      obtain ⟨_,v⟩ := value y
      rcases M.compare (ord x u) (ord y v) with e|e|e
      · exact (p ((edge x y u v).mpr e)).elim
      · exact Subtype.ext (Subtype.ext ((h.2.2 _ _ _ _ u v).1.mpr e))
      exact (q ((edge y x v u).mpr e)).elim
    · intro x p
      obtain ⟨i,u⟩ := value x
      exact M.no_self i ((edge x x u u).mp p)
    · intro x y z p q
      obtain ⟨_,u⟩ := value x
      obtain ⟨_,v⟩ := value y
      obtain ⟨_,w⟩ := value z
      exact (edge x z u w).mpr ((ord z w).1 _ ((edge y z v w).mp q) _ ((edge x y u v).mp p))
  rintro _ ⟨A,_,rfl⟩ step i hi
  obtain ⟨s,e⟩ := M.separate d (P:=fun x => ¬Mem V x A) (by kp_form)
  by_contra bad
  have m := (k.dom _).mpr hi
  obtain ⟨x,hx,u,l⟩ := h.least M s ⟨i.val,m,(e _).mpr ⟨m,bad⟩⟩
  let j : Reduct.Num V := ⟨x,(H.numbers _).mpr (k.sub _ hx)⟩
  have hj := (k.dom j).mp hx
  apply ((e _).mp u).2
  apply step j hj
  intro y hy lt
  by_contra no
  have my := (k.dom _).mpr hy
  exact l _ my ((e _).mpr ⟨my,no⟩) ((k.rel y j).mpr ⟨hy,hj,lt⟩)

end ReadsOrder

theorem program_rank [Nonempty U] (M : KP V) (H : HeadData V)
    (q : FirstUncountable V a H.omega) (Q : Program) (wo : InternalWO H Q) :
    ∃ d r b g, ReadsOrder H Q d r ∧ Rank V d r b g := by
  obtain ⟨d,r,k⟩ := read_order M H Q
  obtain ⟨b,g,h⟩ := (k.linear wo.1).exhaust M (k.least M wo.2) k.sub (M.omega_ord H.least) q.1 q.2.1
  exact ⟨d,r,b,g,k,h⟩

namespace Layer
variable [Nonempty U] (L : Layer V)

theorem same_domain (q : Option ℕ) (x : Reduct.Num L.source) :
    Descent.inside (Eliminate.relation L.original) q x ↔
    Descent.inside (Eliminate.relation L.lifted) q (L.toDoubleHead.numbers x) := by
  cases q with
  | none => rfl
  | some k => exact L.numbers_iso.rel k x x

theorem reads_up (Q : Program) {d r : Obj V} (k : ReadsOrder L.original Q d r) :
    ReadsOrder L.lifted Q d.val r.val := by
  constructor
  · intro x h
    let X : Obj V := ⟨x,d.property.down L.H.kp h⟩
    have m := k.sub X h
    rw [L.original_omega] at m
    exact m
  · intro x
    obtain ⟨i,rfl⟩ := L.numbers.surjective x
    exact (k.dom i).trans (L.same_domain _ i)
  intro x y
  obtain ⟨i,rfl⟩ := L.numbers.surjective x
  obtain ⟨j,rfl⟩ := L.numbers.surjective y
  exact (L.H.class_passage.entry r i.val j.val).symm.trans ((k.rel i j).trans
    (and_congr (L.same_domain _ i) (and_congr (L.same_domain _ j) (L.numbers_iso.rel _ i j))))

/-- 在 N 循环删除的序同构本身在 V 中仍是同一份声明程序的序同构。 -/
def RankedRaw (Q : Program) : Prop :=
  ∃ d r b g : Obj V, ReadsOrder L.original Q d r ∧ Rank (inL V) d r b g ∧
    ReadsOrder L.lifted Q d.val r.val ∧ Rank V d.val r.val b.val g.val

abbrev RankedProgram (Q : Declared.Order) := L.RankedRaw (ofDeclared Q)

theorem rank_raw (Q : Program) (wo : InternalWO L.original Q) : L.RankedRaw Q := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  have q : FirstUncountable L.source L.a L.original.omega := by
    rw [L.original_omega]
    exact L.least
  obtain ⟨d,r,b,g,k,u⟩ := program_rank (L.H.class_kp.retag _ _ _) L.original q Q
    wo
  have rank : Rank (inL V) d r b g := u
  exact ⟨d,r,b,g,k,rank,L.reads_up Q k,L.H.rank_up rank⟩

theorem raw_up {Q : Program} (k : L.RankedRaw Q) : InternalWO L.lifted Q := by
  obtain ⟨d,r,b,g,_,_,read,rank⟩ := k
  exact read.internalWO (L.H.kp.retag _ _ _) (b:=b.val) (g:=g.val) rank

theorem rank_from_L (Q : Declared.Order)
    (h : Valid L.source (fun _ => True) (Original.wo Q)) :
    L.RankedProgram Q ∧ Valid L.target (fun _ => True) (Original.wo Q) := by
  have k := L.rank_raw (ofDeclared Q) ((Bare.valid_wo L.original Q).mp h)
  exact ⟨k,(Bare.valid_wo L.lifted Q).mpr (L.raw_up k)⟩

theorem rank_realClock (Q : Declared.Order) (p : derives GapStudy.RealClock.R Q) :
    L.RankedProgram Q ∧ Valid L.target (fun _ => True) (Original.wo Q) :=
  L.rank_from_L Q (L.original_wo Q p)

end Layer
end
end R5AdmissibleModel
