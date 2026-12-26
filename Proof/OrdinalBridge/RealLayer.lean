import OrdinalBridge.AdmissibleRank
import KPLevels.RealUpper

/-! Low-type recursion in a transitive KP set sharing the ambient reals. -/
namespace OrdinalBridge.RealLayer
open GapStudy.Separation GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA.Second Function BoundedDef Parse
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {a w c z : U} {Ω A : Inside V c}

/-- Every ambient level below `a` belongs to the set `c`. -/
def ContainsLevels (V : Relation U) (a c : U) : Prop :=
  ∀ i, Mem V i a → ∀ b, RealLevel V i b → Mem V b c

/-- At the first uncountable, the limit clause and slicing put the entire
ambient head (as a subset) inside `c`. -/
theorem head_subset (N : KP V) (tr : Head.Trans V c) (n : Head.Omega V w)
    (q : FirstUncountable V a w) (below : ContainsLevels V a c)
    (level : RealLevel V a z) : Sub V z c := by
  letI : Nonempty U := ⟨c⟩
  obtain ⟨g,h⟩ := level
  obtain ⟨_,_,last⟩ := h.2.2.2.2
  have lim := (h.2.2.2.1 _ _ _ _ last).2.2.2.2.1
  intro x m
  obtain ⟨i,l,b,_,_,row,k⟩ := (lim (q.limit N n) x).mp m
  obtain ⟨f,s⟩ := N.slice g i
  exact tr _ (below i l b ⟨f,s.run h row⟩) x k

/-- This uses `KP.head` at the ambient first uncountable. No inner KP
assumption or membership of that ordinal in `c` is needed here. -/
theorem shared_of_levels (N : KP V) (vl : Constructible Truth.checks V)
    (tr : Head.Trans V c) (n : Head.Omega V w) (q : FirstUncountable V a w)
    (below : ContainsLevels V a c) : ∀ b, Sub V b w → Mem V b c := by
  letI : Nonempty U := ⟨c⟩
  obtain ⟨z,h,_⟩ := N.layers q.1
  have view := N.head vl n q h
  have wz := ((view.ord N n q w).mp (q.omega N n)).1
  have room : HeadRoom V w z := ⟨N,vl,n,view,wz⟩
  exact fun _ m => head_subset N tr n q below h _ (room.subset wz m)

section Scene
variable [Nonempty U] (B : Scene V)

/-- Encode any given internal well-order of the entire real set as a
family of real pairs, preserving its edges and the minimum test. -/
theorem display_order {r : U} (lin : Linear V B.D r) (least : HasLeast V B.D r) :
    ∃ I E : B.model.F, (∀ x, B.model.upper x I) ∧ B.Displays E r ∧
      GapStudy.RealClock.Clock B.ground I E := by
  let I : B.model.F := ⟨B.D,fun _ m => m⟩
  have full (x : B.model.R) : B.model.upper x I := x.property
  obtain ⟨E,h⟩ := B.table I r
  have edges : B.Displays E r := by
    intro x y
    refine Iff.trans ?_ (h (B.ground.pair x y)).symm
    constructor
    · exact fun t => ⟨x,full x,y,rfl,t⟩
    rintro ⟨i,_,j,e,t⟩
    obtain ⟨rfl,rfl⟩ := B.ground.pair_eq e
    exact t
  refine ⟨I,E,full,edges,?_,?_,?_,?_⟩
  · exact fun x m t => lin.irrefl _ m ((edges x x).mpr t)
  · exact fun x y z i j k p q => (edges x z).mp
      (lin.trans _ _ _ i j k ((edges x y).mpr p) ((edges y z).mpr q))
  · intro x y i j
    exact (lin.total _ _ i j).imp (edges x y).mp
      (fun t => t.imp Subtype.ext (edges y x).mp)
  rintro Z ⟨x,i,j⟩
  obtain ⟨y,m,t,s⟩ := least Z.val ⟨x.val,i,j⟩
  let Y : B.model.R := ⟨y,m⟩
  exact ⟨Y,m,t,fun u k p l => s u.val k l ((edges u Y).mpr p)⟩

/-- One choice of a family suffices for a designated full-domain order.
The upstream scheme already accepts arbitrary family parameters. -/
theorem full_clock (vl : Constructible Truth.checks V) :
    ∃ I E : B.model.F, (∀ x, B.model.upper x I) ∧ GapStudy.RealClock.Clock B.ground I E := by
  obtain ⟨_,lin,least⟩ := B.kp.wellorder vl B.D
  obtain ⟨I,E,h,_,k⟩ := display_order B lin least
  exact ⟨I,E,h,k⟩
end Scene

/-- The actual upper-bound scene, with the same head names, all ambient
reals, an available full-domain clock, and every same-program WO instance. -/
def Realizes (V : Relation U) (c : U) (Ω A : Inside V c) : Prop :=
  letI : Nonempty (Inside V c) := ⟨Ω⟩
  ∃ Z : Inside V c, Schema.Models (nameHead (inner V c) Ω A Z) Schema.RankedL ∧
    ∃ B : Scene (nameHead (inner V c) Ω A Z),
      B.H.omega = Ω ∧ B.H.height = A ∧ B.H.carrier = Z ∧
      AllReals V Ω.val B.D.val ∧ GapStudy.RealClock.Scheme B.ground ∧
      (∃ I E : B.model.F, (∀ x, B.model.upper x I) ∧ GapStudy.RealClock.Clock B.ground I E) ∧
      ∀ Q : Declared.Order, derives GapStudy.RealClock.R Q → Bare.Holds B.H Q

theorem of_shared (N : KP V) (tr : Head.Trans V c) (M : KP (inner V c))
    (n : Head.Omega V Ω.val) (shared : ∀ b, Sub V b Ω.val → Mem V b c)
    (vl : Constructible Truth.checks (inner V c)) (q : FirstUncountable (inner V c) A Ω) :
    Realizes V c Ω A := by
  letI : Nonempty (Inside V c) := ⟨Ω⟩
  obtain ⟨Z,h⟩ := AdmissibleRank.rankedL N tr M n shared vl q
  obtain ⟨B⟩ := Schema.scene h
  have num : B.H.omega = Ω := (B.H.nameOmega _).mpr rfl
  have ht : B.H.height = A := (B.H.nameHeight _).mpr rfl
  have old : B.H.carrier = Z := (B.H.nameA _).mpr rfl
  refine ⟨Z,h,B,num,ht,old,?_,B.scheme,full_clock B (tag_constructible vl _ _ _),
    fun _ p => B.holds p⟩
  have reals := B.reals
  rw [num] at reals
  intro b
  constructor
  · intro m x l
    let b' : Inside V c := ⟨b,tr _ B.D.property _ m⟩
    exact ((reals b').mp m) ⟨x,tr _ b'.property _ l⟩ l
  intro sub
  exact (reals ⟨b,shared _ sub⟩).mpr (fun x l => sub x.val l)

theorem of_levels (N : KP V) (vlN : Constructible Truth.checks V)
    (tr : Head.Trans V c) (M : KP (inner V c)) (n : Head.Omega V Ω.val)
    (qN : FirstUncountable V a Ω.val) (below : ContainsLevels V a c)
    (vl : Constructible Truth.checks (inner V c)) (q : FirstUncountable (inner V c) A Ω) :
    Realizes V c Ω A :=
  of_shared N tr M n (shared_of_levels N vlN tr n qN below) vl q

section Transfer
variable {Z : Inside V c}

/-- The two copies of the old head and of the numerical sort differ only
by subtype wrappers. The ambient naming here uses the *inner* height. -/
theorem carry (N : KP V) (tr : Head.Trans V c) (n : Head.Omega V Ω.val)
    (shared : ∀ b, Sub V b Ω.val → Mem V b c)
    (H : HeadData (nameHead (inner V c) Ω A Z)) (num : H.omega = Ω)
    (ht : H.height = A) (old : H.carrier = Z) :
    ∀ Q : Declared.Order, Bare.Holds H Q →
      Valid (nameHead V Ω.val A.val Z.val) (fun _ => True) (Original.wo Q) := by
  let S := nameHead (inner V c) Ω A Z
  let T := nameHead V Ω.val A.val Z.val
  let core : Core V := ⟨N,Ω.val,n⟩
  let map := core.passage tr Ω.property
  let o : Old S ≃ Old T := {
    toFun x := ⟨x.val.val,x.property⟩
    invFun x := ⟨⟨x.val,tr _ Z.property _ x.property⟩,x.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  have same : SameLanguage (part S) (part T) o := by
    constructor
    intro k x y
    match k with
    | 3 | 5 | 7 => exact Subtype.val_inj.symm
    | 0 | 1 | 2 | 4 | 6 | 8 | 9 | _+10 => rfl
  have tz := H.trans
  rw [old] at tz
  have ords := H.ordinals
  rw [ht] at ords
  have wz := H.shared
  rw [num] at wz
  let K : HeadData T := {
    base := (N.retag _ _ _).basic
    carrier := Z.val
    height := A.val
    omega := Ω.val
    nameA := fun _ => Iff.rfl
    nameHeight := fun _ => Iff.rfl
    nameOmega := fun _ => Iff.rfl
    old := fun _ => Iff.rfl
    trans := fun x m y k => tz ⟨x,tr _ Z.property _ m⟩ m
      ⟨y,tr _ (tr _ Z.property _ m) _ k⟩ k
    least := n
    numbers := fun _ => Iff.rfl
    shared := wz
    ordinals := by
      intro x
      constructor
      · intro m
        let X : Inside V c := ⟨x,tr _ A.property _ m⟩
        obtain ⟨l,k⟩ := (ords X).mp m
        exact ⟨l,(map.ordinal X).mp k⟩
      rintro ⟨m,k⟩
      let X : Inside V c := ⟨x,tr _ Z.property _ m⟩
      exact (ords X).mpr ⟨m,(map.ordinal X).mpr k⟩
    model := same.head H.model }
  let e : Reduct.Num S ≃ Reduct.Num T := {
    toFun x := ⟨x.val.val,x.property⟩
    invFun x := ⟨⟨x.val,tr _ Ω.property _ x.property⟩,x.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  have nums : SameLanguage (Eliminate.relation H) (Eliminate.relation K) e := by
    constructor
    intro k i j
    have eq : o (NatPlus.wObj H) = NatPlus.wObj K := by
      apply Subtype.ext
      exact congrArg (fun t : Inside V c => t.val) num
    have s := same.run (BareRun.formula k) (NatPlus.wObj H)
      (OldInduction.old H i) (OldInduction.old H j)
    rw [eq] at s
    exact s
  have sets (P : Reduct.Num T → Prop) : Reals T P ↔ Reals S (P ∘ e) := by
    constructor
    · rintro ⟨x,m,rfl⟩
      exact ⟨⟨x,shared x m⟩,fun y => m y.val,rfl⟩
    rintro ⟨x,m,h⟩
    refine ⟨x.val,fun y t => m ⟨y,tr _ x.property _ t⟩ t,?_⟩
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact congrFun h j
  intro Q h
  let p := Descent.declaredWO Q.dom Q.rel
  exact (Bare.valid_translation K p).mpr (nums.valid sets
    ((Bare.valid_translation H p).mp ((Bare.valid_wo H Q).mpr h)))

/-- The same declared domain and comparison programs satisfy the ambient
WO sentence, with exactly the named old head from the inner scene. -/
theorem Realizes.transfer (h : Realizes V c Ω A) (N : KP V) (tr : Head.Trans V c)
    (n : Head.Omega V Ω.val) :
    ∃ Z : Inside V c, Schema.Models (nameHead (inner V c) Ω A Z) Schema.RankedL ∧
      ∀ Q : Declared.Order, derives GapStudy.RealClock.R Q →
        Valid (nameHead V Ω.val A.val Z.val) (fun _ => True) (Original.wo Q) := by
  obtain ⟨Z,t,B,num,ht,old,rs,_,_,wo⟩ := h
  have shared : ∀ b, Sub V b Ω.val → Mem V b c :=
    fun _ m => tr _ B.D.property _ ((rs _).mpr m)
  exact ⟨Z,t,fun Q p => carry N tr n shared B.H num ht old Q (wo Q p)⟩
end Transfer

section Levels

/-- A clean surjection between objects of a transitive set can be read in
both directions. Every coordinate belongs to the smaller universe. -/
theorem surj_iff {W : Type} {T : ℕ → W → W → Prop} (B : Passage V T) (g w a : U) :
    Graph.Surj V g w a ↔ Graph.Surj T (B.e g) (B.e w) (B.e a) := by
  refine and_congr (B.onDomain _ _) (B.members_iff a ?_ ?_)
  · intro y
    constructor
    · rintro ⟨x,t⟩
      exact ⟨_,(B.entry _ _ _).mp t⟩
    rintro ⟨x,p,m,h⟩
    obtain ⟨p,rfl⟩ := B.down _ _ m
    obtain ⟨x,rfl⟩ := (B.coords h).1
    exact ⟨_,(B.entry _ _ _).mpr ⟨_,m,h⟩⟩
  rintro y ⟨x,p,m,h⟩
  obtain ⟨p,rfl⟩ := B.down _ _ m
  exact (B.coords h).2

/-- Once the ambient first uncountable itself belongs to the inner KP
model, containment of the head gives the same first uncountable inside. -/
theorem same_first (N : KP V) (vl : Constructible Truth.checks V)
    (tr : Head.Trans V c) (M : KP (inner V c)) (n : Head.Omega V Ω.val)
    (q : FirstUncountable V A.val Ω.val) (h : RealLevel V A.val z) (sub : Sub V z c) :
    FirstUncountable (inner V c) A Ω := by
  letI : Nonempty U := ⟨c⟩
  letI : Nonempty (Inside V c) := ⟨Ω⟩
  let core : Core V := ⟨N,Ω.val,n⟩
  let B := core.passage tr Ω.property
  have view := N.head vl n q h
  have room : HeadRoom V Ω.val z :=
    ⟨N,vl,n,view,((view.ord N n q _).mp (q.omega N n)).1⟩
  apply (M.w1_iff (AdmissibleRank.inner_omega tr n) A).mp
  refine ⟨(B.ordinal A).mpr q.1,?_,?_⟩
  · rintro (empty|⟨g,u⟩)
    · exact empty Ω (q.omega N n)
    exact q.2.1 (N.least_representative (N.omega_ord n) ((surj_iff B g Ω A).mp u))
  intro i m
  by_cases e : ∃ x, Mem V x i.val
  · obtain ⟨x,k⟩ := e
    obtain ⟨g,t,u⟩ := room.enumerate ((view.ord N n q _).mp m).1 k
    exact .inr ⟨_,(surj_iff B ⟨g,sub _ t⟩ Ω i).mpr u⟩
  exact .inl (fun x k => e ⟨x.val,k⟩)

/-- The inner KP axioms supply the closure used for history absoluteness. -/
theorem safe (tr : Head.Trans V c) (M : KP (inner V c)) : SafeHull V c := by
  refine ⟨tr,?_,?_⟩
  · intro x m
    obtain ⟨u,h⟩ := M.get_sum ⟨x,m⟩
    refine ⟨u.val,u.property,?_,?_⟩
    · intro y k z l
      exact h.1 ⟨y,tr _ m _ k⟩ k ⟨z,tr _ (tr _ m _ k) _ l⟩ l
    intro z l
    obtain ⟨y,k,t⟩ := h.2 ⟨z,tr _ u.property _ l⟩ l
    exact ⟨y.val,k,t⟩
  intro x m y k
  let X : Inside V c := ⟨x,m⟩
  let Y : Inside V c := ⟨y,k⟩
  obtain ⟨u,h⟩ := M.facts.double X Y
  refine ⟨u.val,u.property,fun z => ?_⟩
  constructor
  · intro l
    exact ((h ⟨z,tr _ u.property _ l⟩).mp l).imp (congrArg Subtype.val) (congrArg Subtype.val)
  rintro (rfl|rfl)
  · exact (h X).mpr (.inl rfl)
  exact (h Y).mpr (.inr rfl)

/-- An actual constructible level satisfying KP recognizes its own
constructible universe. Limit height follows from successor closure. -/
theorem level_vl {μ : U} (N : KP V) (n : Head.Omega V w) (wc : Mem V w c)
    (level : RealLevel V μ c) (M : KP (inner V c)) :
    Constructible Truth.checks (inner V c) := by
  letI : Nonempty U := ⟨c⟩
  letI : Nonempty (Inside V c) := ⟨⟨w,wc⟩⟩
  obtain ⟨tr,sub⟩ := level.cumulative N
  let core : Core V := ⟨N,w,n⟩
  let B := core.passage tr wc
  obtain ⟨f,p⟩ := level
  have lim : ¬∃ i, Levels.Before V i μ := by
    rintro ⟨i,k⟩
    let I : Inside V c := ⟨i,sub _ k.1⟩
    obtain ⟨J,h⟩ := M.successor I
    have o := KP.succ_ord (PairLex.member_ord p.1 k.1) ((B.succ I J).mp h)
    have l := N.level_bound p J.property o
    have m : Mem V i J.val := (h I).mpr (.inr rfl)
    rcases k.2 _ l with u|u
    · exact N.no_self _ (o.1 _ m _ u)
    exact N.no_self _ (u ▸ m)
  obtain ⟨_,_,last⟩ := p.2.2.2.2
  obtain ⟨_,_,_,empty,join,_⟩ := p.2.2.2.1 _ _ _ _ last
  intro x
  obtain ⟨i,l,b,_,_,row,m⟩ := (join ⟨fun e => empty e w wc,lim⟩ x.val).mp x.property
  let I : Inside V c := ⟨i,sub _ l⟩
  obtain ⟨z,⟨g,h⟩,_⟩ := M.layers ((B.ordinal I).mpr (PairLex.member_ord p.1 l))
  obtain ⟨_,s⟩ := N.slice f i
  have outer := (core.history wc (safe tr M) I g z).mp h
  have eq : z.val = b := (Levels.History.kp_unique core outer (s.run p row)).2
  have t := (Levels.history_real (σ:=histEnv I g z) (D:=fun _ => True)
    (ζ:=fun _ _ => False) (Truth.checked _)).mpr h
  have hit : Mem V x.val z.val := eq.symm ▸ m
  exact ⟨I,g,z,(Levels.history_iff (σ:=histEnv I g z) Truth.checks).mp t,hit⟩
/-- The ambient levels indexed by ordinals in a transitive KP set
belong to that set, by absoluteness and uniqueness of histories. -/
theorem contains_of_kp (N : KP V) (tr : Head.Trans V c) (M : KP (inner V c))
    (n : Head.Omega V Ω.val) (ord : Head.Ord V A.val) : ContainsLevels V A.val c := by
  letI : Nonempty U := ⟨c⟩
  letI : Nonempty (Inside V c) := ⟨Ω⟩
  let core : Core V := ⟨N,Ω.val,n⟩
  let B := core.passage tr Ω.property
  intro i k b level
  let I : Inside V c := ⟨i,tr _ A.property _ k⟩
  obtain ⟨u,⟨g,p⟩,_⟩ := M.layers ((B.ordinal I).mpr (PairLex.member_ord ord k))
  have e : RealLevel V i u.val := ⟨_,(core.history Ω.property (safe tr M) I g u).mp p⟩
  obtain ⟨_,_,uniq⟩ := N.layers level.ord
  exact ((uniq _ e).trans (uniq _ level).symm) ▸ u.property

/-- Reading the marked portion of `RankedL` recovers the actual level at
the supplied names. The auxiliary relations do not change membership. -/
theorem named_level {Z : Inside V c}
    (h : Schema.Models (nameHead (inner V c) Ω A Z) Schema.RankedL) :
    RealLevel (inner V c) A Z := by
  letI : Nonempty (Inside V c) := ⟨Ω⟩
  have y : Schema.Models (nameHead (inner V c) Ω A Z) Schema.Marked :=
    fun _ m => h _ (.inr m)
  obtain ⟨_,_,_,i,z,_,_,e,t⟩ := Schema.marked_models.mp y
  have hi : i = A := (t i i).2.2.1.mpr rfl
  have hz : z = Z := (t z z).2.1.mpr rfl
  subst i z
  exact e

/-- No separate shared-real, inner constructibility or inner cardinal
hypothesis is needed for an actual KP level strictly above ambient ω₁.
The last clause uses the ambient level at ω₁ with the original program. -/
theorem of_admissible {μ : U} (N : KP V) (vlN : Constructible Truth.checks V)
    (n : Head.Omega V w) (q : FirstUncountable V a w)
    (high : Mem V a μ) (level : RealLevel V μ c) (M : KP (inner V c)) :
    ∃ Ω A : Inside V c, Ω.val = w ∧ A.val = a ∧ Realizes V c Ω A ∧
      ∀ z, RealLevel V a z → ∀ Q : Declared.Order, derives GapStudy.RealClock.R Q →
        Valid (nameHead V w a z) (fun _ => True) (Original.wo Q) := by
  letI : Nonempty U := ⟨c⟩
  obtain ⟨tr,sub⟩ := level.cumulative N
  let A : Inside V c := ⟨a,sub a high⟩
  let Ω : Inside V c := ⟨w,tr _ A.property _ (q.omega N n)⟩
  have below := contains_of_kp (Ω:=Ω) (A:=A) N tr M n q.1
  have vl := level_vl N n Ω.property level M
  obtain ⟨z,h,uniq⟩ := N.layers q.1
  have first := same_first (Ω:=Ω) (A:=A) N vlN tr M n q h (h.sub N level high)
  have impl := of_levels N vlN tr M n q below vl first
  refine ⟨Ω,A,rfl,rfl,impl,?_⟩
  obtain ⟨Z,t,wo⟩ := impl.transfer N tr n
  obtain ⟨g,run⟩ := named_level t
  let core : Core V := ⟨N,w,n⟩
  have e : RealLevel V a Z.val := ⟨_,(core.history Ω.property (safe tr M) A g Z).mp run⟩
  intro b k
  rw [(uniq b k).trans (uniq _ e).symm]
  exact wo
end Levels

#print axioms contains_of_kp
#print axioms named_level
#print axioms of_admissible
#print axioms surj_iff
#print axioms same_first
#print axioms safe
#print axioms level_vl
#print axioms carry
#print axioms Realizes.transfer
#print axioms head_subset
#print axioms shared_of_levels
#print axioms display_order
#print axioms full_clock
#print axioms of_shared
#print axioms of_levels
end
end OrdinalBridge.RealLayer
