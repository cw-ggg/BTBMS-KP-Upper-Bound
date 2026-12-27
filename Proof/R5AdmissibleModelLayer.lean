import R5AdmissibleModelKP

/-! 环境 V 的原始隶属关系，N 的域是 Obj V，M 是 N 中实际的 L_α。
`D₁` 为内部断言的模型语义，未调用外部标准性。 -/
namespace R5AdmissibleModel
open GapStudy.Separation GapStudy.ThreeSort.Arithmetic
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA.Second Function BoundedDef Parse Truth Formula
open OrdinalBridge
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop}

def D₁ (V : Relation U) : Prop := KP V ∧ ∃ w ω₁ μ c,
  Head.Omega V w ∧ FirstUncountable V ω₁ w ∧ Mem V ω₁ μ ∧ RealLevel V μ c ∧ CheckedKP V c

variable [Nonempty U]

/-- 在 N 中构造的全体赋值与满足表，作为 V 中的集合恰是原来的两张表。 -/
theorem table_in_L (H : Core V) (c : Obj V) {d t : U} (row : RowTest V c.val d t) :
    ∃ D T : Obj V, D.val = d ∧ T.val = t ∧ RowTest (inL V) c D T := by
  letI : Nonempty (Obj V) := ⟨H.natural⟩
  obtain ⟨D,T,k⟩ := H.innerCore.satisfaction c
  obtain ⟨p,q⟩ := kp_row_unique H ((H.class_window.kp_row_absolute H c D T).mp k) row
  exact ⟨D,T,p,q,k⟩

/-- 传递性保证两份 M 只相差子类型包装。 -/
def insideEquiv (H : Core V) (c : Obj V) : Inside V c.val ≃ Inside (inL V) c where
  toFun x := ⟨⟨x.val,c.property.down H.kp x.property⟩,x.property⟩
  invFun x := ⟨x.val.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem inner_kp (H : Core V) (c : Obj V) (wc : Mem V H.omega c.val)
    (check : CheckedKP V c.val) : KP (inner (inL V) c) := by
  letI : Nonempty (Inside V c.val) := ⟨⟨_,wc⟩⟩
  letI : Nonempty (Inside (inL V) c) := ⟨⟨H.natural,wc⟩⟩
  have iso : SameLanguage (inner V c.val) (inner (inL V) c) (insideEquiv H c) :=
    ⟨fun _ _ _ => Iff.rfl⟩
  exact Schema.base_iff.mp (fun p h => iso.valid (D:=fun _ => True) (fun _ => Iff.rfl)
    (Schema.base_iff.mpr (checked_kp H wc check) p h))

structure Layer (V : Relation U) [Nonempty U] extends DoubleHead V where
  ω₁ : U
  first : FirstUncountable V ω₁ H.omega
  le : Upto V ω₁ a.val
  μ : Obj V
  c : Obj V
  high : Mem V ω₁ μ.val
  topLevel : RealLevel (inL V) μ c
  checked : CheckedKP V c.val

theorem layer (h : D₁ V) : Nonempty (Layer V) := by
  obtain ⟨M,w,ω₁,μ,c,n,q,k,l,s⟩ := h
  let H : Core V := ⟨M,w,n⟩
  letI : Nonempty (Obj V) := ⟨H.natural⟩
  obtain ⟨a,first,le⟩ := H.class_first q
  obtain ⟨z,e,_⟩ := H.class_kp.layers first.1
  let i : Obj V := ⟨μ,M.inL_ord l.ord⟩
  let b : Obj V := ⟨c,l.isL M⟩
  exact ⟨⟨⟨H,a,z,first,e⟩,ω₁,q,le,i,b,k,(H.class_level i b).mpr l,s⟩⟩

namespace Layer
variable (L : Layer V)

theorem above : Mem (inL V) L.a L.μ := by
  rcases L.le with h|h
  · exact ((L.H.same_ord L.μ).mp L.topLevel.ord).1 _ L.high _ h
  change Mem V L.a.val L.μ.val
  rw [h]
  exact L.high

theorem trans : Head.Trans (inL V) L.c := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  exact (L.topLevel.cumulative L.H.class_kp).1

def height : Inside (inL V) L.c := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  exact ⟨L.a,(L.topLevel.cumulative L.H.class_kp).2 _ L.above⟩

def numObj : Inside (inL V) L.c := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  exact ⟨L.H.natural,L.trans _ L.height.property _ (L.least.omega L.H.class_kp L.H.same_numbers)⟩

theorem model : KP (inner (inL V) L.c) := inner_kp L.H L.c L.numObj.property L.checked

theorem shared (b : Obj V) (s : Sub (inL V) b L.H.natural) : Mem (inL V) b L.c := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  exact L.toDoubleHead.level.sub L.H.class_kp L.topLevel L.above _
    (L.H.class_kp.reals_in_level L.H.class_vl L.H.same_numbers L.least L.toDoubleHead.level s)

/-- 用 V 本身的隶属关系确定共享范围。 -/
theorem real_iff (b : U) (s : Sub V b L.H.omega) : Mem V b L.c.val ↔ InL V b :=
  ⟨fun h => L.c.property.down L.H.kp h,
    fun h => L.shared ⟨b,h⟩ fun x => s x.val⟩

theorem same_first : FirstUncountable (inner (inL V) L.c) L.height L.numObj := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  exact RealLayer.same_first L.H.class_kp L.H.class_vl L.trans L.model L.H.same_numbers
    L.least L.level (L.level.sub L.H.class_kp L.topLevel L.above)

theorem realizes : RealLayer.Realizes (inL V) L.c L.numObj L.height := by
  have vl := RealLayer.level_vl L.H.class_kp L.H.same_numbers L.numObj.property L.topLevel L.model
  exact RealLayer.of_shared L.H.class_kp L.trans L.model L.H.same_numbers L.shared vl L.same_first

theorem original_wo (Q : Declared.Order) (p : derives GapStudy.RealClock.R Q) :
    Valid L.source (fun _ => True) (Original.wo Q) := by
  obtain ⟨_,_,_,_,_,h⟩ := RealLayer.of_admissible L.H.class_kp L.H.class_vl L.H.same_numbers
    L.least L.above L.topLevel L.model
  exact h L.z L.level Q p

theorem families (d : Inside (inL V) L.c) :
    ∃ F, ∀ b, Mem (inL V) b F ↔ ∃ X : Inside (inL V) L.c, X.val = b ∧
      Sub (inner (inL V) L.c) X d := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  obtain ⟨F,e⟩ := L.H.class_kp.separate L.c (P:=fun x => Sub (inL V) x d.val) (by kp_form)
  refine ⟨F,fun b => (e b).trans ?_⟩
  constructor
  · exact fun p => ⟨⟨b,p.1⟩,rfl,fun x => p.2 x.val⟩
  rintro ⟨X,rfl,s⟩
  exact ⟨X.property,fun y m => s ⟨y,L.trans _ X.property _ m⟩ m⟩


/-- 用 N 中的候选赋值域与 M 取交，再由内部前缀归纳证其完备。
参数列长度无需来自元理论中的自然数。 -/
theorem finite_parameters {f : Obj V} (h : Val.FunctionTo (inL V) L.c f) :
    Mem (inL V) f L.c := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  let G := L.H.innerCore
  have s := RealLayer.safe L.trans L.model
  obtain ⟨d,v⟩ := G.valuations L.c
  obtain ⟨b,e⟩ := G.kp.separate d (Def.mem ident (.const L.c))
  suffices Val.Local (inL V) L.c b from ((e _).mp (Valuation.full G this h)).2
  refine ⟨fun x m => (v.1 x).mp ((e _).mp m).1,?_,?_⟩
  · obtain ⟨z,m,l⟩ := G.least.1.1
    obtain ⟨u,k,r⟩ := v.2.1
    obtain rfl : z=u := G.ext _ _ (fun i => iff_of_false (l i) (r i))
    exact ⟨_,(e _).mpr ⟨k,L.trans _ L.numObj.property _ m⟩,r⟩
  intro x mx y my
  obtain ⟨i,j⟩ := (e x).mp mx
  obtain ⟨w,u,k⟩ := v.2.2 x i y my
  refine ⟨w,(e w).mpr ⟨u,?_⟩,k⟩
  obtain ⟨n,l,_,_,p⟩ := k
  obtain ⟨z,m,q⟩ := s.closed.pair n y (L.trans _ L.numObj.property _ (l _ G.least.1)) my
  obtain ⟨w',t,r⟩ := s.closed.add _ _ j m
  have eq : w=w' := G.ext _ _ fun x => (p x).trans ((or_congr Iff.rfl
    ⟨fun k => G.same_pair k q,by rintro rfl; exact q⟩).trans (r x).symm)
  exact eq.symm ▸ t

/-- M 中集合的整张满足表可直接作为 N 中的满足表使用。 -/
theorem inner_table (a : Inside (inL V) L.c) : ∃ d t : Inside (inL V) L.c,
    RowTest (inner (inL V) L.c) a d t ∧ RowTest (inL V) a.val d.val t.val := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  letI : Nonempty (Inside (inL V) L.c) := ⟨L.numObj⟩
  obtain ⟨G⟩ := L.model.with_omega
  obtain ⟨d,t,k⟩ := G.satisfaction a
  let B := L.H.innerCore.asWindow (RealLayer.safe L.trans L.model) L.numObj.property
  exact ⟨d,t,k,(B.kp_row_absolute L.H.innerCore _ _ _).mp k⟩

end Layer

section Passage
variable {J : Type} {T : ℕ → J → J → Prop} (P : Passage V T)

omit [Nonempty U] in
theorem code_up {f : U} (h : SmallCode V f) : SmallCode T (P.e f) := by
  obtain ⟨s,m,u⟩ := h
  refine ⟨_,(P.mem _ _).mp m,?_⟩
  intro z l
  obtain ⟨x,rfl⟩ := P.down _ _ l
  obtain ⟨n,b,k⟩ := u x ((P.mem _ _).mpr l)
  refine ⟨P.e n,P.e b,?_⟩
  rcases k with h|⟨p,q⟩|⟨p,y,z,r,i,j⟩|⟨p,m,d,y,z,t,j,a,o,r,v,g,w,i⟩
  · exact .inl (h.imp (P.node _ _ _ _).mp (P.node _ _ _ _).mp)
  · exact .inr (.inl ⟨(P.node _ _ _ _).mp p,(P.mem _ _).mp q⟩)
  · exact .inr (.inr (.inl ⟨(P.node _ _ _ _).mp p,_,_,(P.pair _ _ _).mp r,
      (P.mem _ _).mp i,(P.mem _ _).mp j⟩))
  exact .inr (.inr (.inr ⟨(P.node _ _ _ _).mp p,_,_,_,_,_,_,(P.succ _ _).mp a,
    (P.node _ _ _ _).mp o,(P.pair _ _ _).mp r,(P.node _ _ _ _).mp v,
    (P.pair _ _ _).mp g,(P.mem _ _).mp w,(P.mem _ _).mp i⟩))

omit [Nonempty U] in
theorem read_iff (G : Core T) (d t f v x y : U) : ReadTwo V d t f v x y ↔
    ReadTwo T (P.e d) (P.e t) (P.e f) (P.e v) (P.e x) (P.e y) :=
  P.exists_mem d fun i => and_congr (P.kp_append G i v x)
    (P.exists_mem d fun j => and_congr (P.kp_append G j i y) (P.entry _ _ _))
end Passage

/-- 传回 N 的是对全部内部码的检验，且赋值域、真值表与 V 的一致。 -/
theorem Layer.checked_in_L (L : Layer V) : CheckedKP (inL V) L.c := by
  obtain ⟨_,d,t,row,sch⟩ := L.checked
  obtain ⟨D,T,rfl,rfl,r⟩ := table_in_L L.H L.c row
  let P := L.H.class_passage
  let e := insideEquiv L.H L.c
  refine ⟨RealLayer.safe L.trans L.model,D,T,r,?_⟩
  intro f v h
  obtain ⟨m,n,i,j,k,a,b,u⟩ := h
  have args : Args V D.val f.val v.val := ⟨m,n.val,i.val,j.val,(P.onDomain _ _).mp k,
    (P.succ _ _).mp a,(P.succ _ _).mp b,P.well_up u⟩
  obtain ⟨ind,small⟩ := sch _ _ args
  have ev (x y : Inside (inL V) L.c) := read_iff P L.H D T f v x.val y.val
  constructor
  · intro y step x
    apply (ev x y).mpr
    refine ind (e.symm y) ?_ (e.symm x)
    intro z ih
    exact (ev (e z) y).mp (step (e z) (fun w p => (ev w y).mpr (ih (e.symm w) p)))
  intro sc c
  obtain ⟨sep,collect⟩ := small (code_up P sc) (e.symm c)
  constructor
  · intro y
    obtain ⟨b,g⟩ := sep (e.symm y)
    exact ⟨e b,fun x => (g (e.symm x)).trans (and_congr Iff.rfl (ev x y).symm)⟩
  intro given
  have all (x : Inside V L.c.val) (m : Mem V x.val c.val.val) :
      ∃ y : Inside V L.c.val, ReadTwo V D.val T.val f.val v.val x.val y.val := by
    obtain ⟨y,p⟩ := given (e x) m
    exact ⟨e.symm y,(ev (e x) y).mp p⟩
  obtain ⟨b,g⟩ := collect all
  refine ⟨e b,?_⟩
  intro x m
  obtain ⟨y,j,k⟩ := g (e.symm x) m
  exact ⟨e y,j,(ev x (e y)).mpr k⟩

end
end R5AdmissibleModel
