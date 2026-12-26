import R5AdmissibleSemanticsBridge

/-! 同一张外层真值表上验证实数递归和两类概括。内外可使用不同标签。 -/
namespace R5AdmissibleSemantics
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef Parse Truth
variable {U W : Type} {V : Relation U} {T : Relation W} (L : Window V T)
  (H : Core T) {a d t A f p i x G : U} {c e s b : W}

theorem lift_adjoin (h : Adjoins V A G a) : Adjoins T (L.e A) (L.e G) (L.e a) := by
  intro y
  constructor
  · intro m
    obtain ⟨y,rfl⟩ := L.down _ _ m
    exact ((h _).mp ((L.mem _ _).mpr m)).imp (L.mem _ _).mp (congrArg L.e)
  rintro (m|rfl)
  · obtain ⟨y,rfl⟩ := L.down _ _ m
    exact (L.mem _ _).mp ((h y).mpr (.inl ((L.mem _ _).mpr m)))
  exact (L.mem _ _).mp ((h _).mpr (.inr rfl))

include H

theorem query_abs (a d t f p G i x : U) : Query V (Val.Append V) f p a d t G i x ↔
    Query T (Val.Append T) (L.e f) (L.e p) (L.e a) (L.e d) (L.e t) (L.e G) (L.e i) (L.e x) := by
  unfold Query
  refine and_congr (L.mem _ _) (and_congr (L.mem _ _) (and_congr (L.mem _ _)
    (and_congr (L.mem _ _) ?_)))
  apply L.exists_mem
  intro u
  apply and_congr (L.toPassage.kp_append H _ _ _)
  apply L.exists_mem
  intro v
  apply and_congr (L.toPassage.kp_append H _ _ _)
  apply L.exists_mem
  intro z
  exact and_congr (L.toPassage.kp_append H _ _ _) (L.entry _ _ _)

variable [Nonempty U] [Nonempty W]

/-- 外层守卫只需要通过语法检查。特别是没有假设外层和内层对 f 的真值相合。 -/
theorem window_read (K : Core V) (k : RowTest T c e s)
    (inside : ∀z, Mem T (L.e z) c) (g : Guarded T b (L.e p) (L.e A) c)
    (tree : Tree T b) (l : Mem T (L.e f) b)
    (params : Val.FunctionTo V A p) (mi : Mem V i A) (mx : Mem V x A) (G : U) :
    ReadAt V A f p G i x ↔
      Query T (Val.Append T) (L.e f) (L.e p) c e s (L.e G) (L.e i) (L.e x) := by
  obtain ⟨a,ad⟩ := K.kp.adjoin A G
  obtain ⟨d,t,h⟩ := K.satisfaction a
  have ad' := lift_adjoin L (A:=A) (G:=G) ad
  have sub : Sub T (L.e a) c := by
    intro y m
    obtain ⟨z,rfl⟩ := L.down _ _ m
    exact inside _
  have params' : Val.FunctionTo T (L.e a) (L.e p) := by
    apply (L.functionTo _ _).mp
    obtain ⟨n,fin,len,rng⟩ := params
    exact ⟨n,fin,len,fun _ _ q => (ad _).mpr (.inl (rng _ _ q))⟩
  have g' : Guarded T b (L.e p) (L.e a) c := by
    intro f m n q N
    obtain ⟨j,y,u,v,z,r,S,w,t₁,t₂,t₃,t₄,r₀,r₁⟩ := g _ m _ _ N
    exact ⟨j,y,u,v,z,r,S,w,t₁,t₂,t₃,t₄,fun _ m => (ad' _).mpr (.inl (r₀ _ m)),r₁⟩
  rw [read_iff K (A:=A) (G:=G) ad h,query_abs L H,
    ←read_iff H ad' ((L.kp_row_absolute H a d t).mp h)]
  exact read_outer H ad' k g' tree l params' sub ((ad' _).mpr (.inl ((L.mem _ _).mp mi)))
    ((ad' _).mpr (.inl ((L.mem _ _).mp mx)))

variable (B : Scene V) (k : RowTest T c e s) (inside : ∀z, Mem T (L.e z) c)
    (g : Guarded T b (L.e p) (L.e A) c) (tree : Tree T b) (l : Mem T (L.e f) b)
    (params : Val.FunctionTo V A p) (real : Sub V B.D A)
include k inside g tree l params real

theorem outer_scheme (I E : B.model.F) (clock : GapStudy.RealClock.Clock B.ground I E) :
    ∃F : B.model.F,
      (∀z, B.model.upper z F → ∃j, B.model.upper j I ∧ ∃x, B.ground.pair j x=z) ∧
      ∀i, B.model.upper i I → ∃G, GapStudy.RealClock.Restricts B.ground I E F i G ∧
        ∀x, B.ground.edge F i x ↔ Query T (Val.Append T) (L.e f) (L.e p) c e s
          (L.e G.val) (L.e i.val) (L.e x.val) := by
  obtain ⟨F,clean,h⟩ := internal_scheme B I E clock A f p
  refine ⟨F,clean,?_⟩
  intro i m
  obtain ⟨G,r,u⟩ := h i m
  exact ⟨G,r,fun x => (u x).trans (window_read L H (core B) k inside g tree l params
    (real _ i.property) (real _ x.property) G.val)⟩

theorem outer_both (numbers : Sub V B.H.omega A) (G i : U) (mi : Mem V i A) :
    (∃w : B.model.R, ∀x, B.model.lower x w ↔ Query T (Val.Append T) (L.e f) (L.e p)
      c e s (L.e G) (L.e i) (L.e x.val)) ∧
    (∃w : B.model.F, ∀x, B.model.upper x w ↔ Query T (Val.Append T) (L.e f) (L.e p)
      c e s (L.e G) (L.e i) (L.e x.val)) := by
  obtain ⟨⟨u,h⟩,⟨v,q⟩⟩ := both_sorts B A f p G i
  have r {x : U} := window_read L H (x:=x) (core B) k inside g tree l params mi
  exact ⟨⟨u,fun x => (h x).trans (r (numbers _ ((B.H.numbers _).mp x.property)) G)⟩,
    ⟨v,fun x => (q x).trans (r (real _ x.property) G)⟩⟩

omit H k inside g tree l params real [Nonempty W] in
/-- 小载体可依参数列而取。构造不要求所有第三类对象在内层组成集合。 -/
theorem carrier {n : U} (fin : FiniteOrd V n) (len : Graph.OnDomain V p n) :
    ∃A, Val.FunctionTo V A p ∧ Sub V B.D A ∧ Sub V B.H.omega A := by
  obtain ⟨A,u,m,h,r,_⟩ := (core B).ready p B.D p
  refine ⟨A,⟨n,fin,len,?_⟩,u.1 _ r,u.1 _ m⟩
  rintro i y ⟨z,l,k⟩
  exact (coords u.1 (u.1 _ h _ l) k).2

end R5AdmissibleSemantics
