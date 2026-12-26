import R5TRExtraBodyCurrent
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRExtraBody
open R5TRNeighbors
open R5TRLastWord (trunk)
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback
open Primrec (fst snd const)
noncomputable section
open R5TRSplit
open GapStudy.ThreeSort.Local R5TRClock R5TRAlignment.Frame R5TRRegistration R5TRFibres
open R5TRPropagate (Window)
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {D : Frozen G}
  {W : Window G} {F : M.F} {p q x y : M.R} {n : ℕ} {i a H b J j l r k s t d z : M.N}
open R5TRLastWord (Reads)
open R5TRPropagate (limit Table entry)
open R5TRAssembly.Request (allSlots)
open R5TRClosed (physicalAddr record)
open R5TRClosedKeys (trunkLow countLow childLow)
open R5TRTerminal (Read Body Children selected good)
open R5TRSibling (AtName dictionary firstKey Chain)
open R5TRBooks (col domainAt graphAt)
open R5TRMixed (rootAt oldIndex currentIff)
open OmegaY.PTO.Gap.SetTree (Term)
variable {facts : Facts M} {u v w e τ γ : M.R} {X : Type} {Γ : Ctx M X}
  {A : Axis M} {L U : M.N} {V tag : M.R}
open R5TRExtraStart (Gate)
open R5TRExtraStart.Port.R5TRAssembly (Start Span)
open R5TRExtraStart.Port.R5TRJoined (Actual)
open R5TRExtraStart.Port.R5TRMixed (Occurs Alias group keys same domain restore aliasLow
  prior oldRead Earlier PaidClosed paidOfRoots rows cleared Roots)
open R5TRMixed (parts partsLow)
variable {T : Start f facts} {ρ : Span T} {b₀ : M.R}
local notation "Q" => allSlots G q
local notation "σ" => G.pair Q τ
local notation "H₀" => trunk R (f.p.stateAt s) a
local notation "B₀" => physicalAddr R a (root R a H₀ i)
local notation "D₀" => dictionary T.W f facts
local notation "P₀" => R5TRExtraStart.bottom T Q τ

theorem source (d : Actual T) (v : Chosen G T.P ρ.mothers q) (tok : G.edge (tokens T.W T.F) Q τ)
    (seed : PaidClosed T q) (test : Earlier T q) (b : M.R) :
    Nonempty (Read G (group T q b) (P₀)) ∨
      ∃ D : Axis M, D.Defined ∧ Nonempty (Read G (group T q b) (good G D)) := by
  by_cases cur : Current G b
  · exact .inl ⟨fresh d v tok cur⟩
  by_cases any : ∃ x, (group T q b).has x
  · obtain ⟨x,h⟩ := any
    obtain ⟨_,_,_,_,hit⟩ := domain.mp h.1
    have e := (congrArg (fourth G) (same h)).symm.trans (fourthAt (f:=f) x)
    rcases prior v τ hit (fun c => cur ((same h) ▸ c)) with ⟨g,_⟩|⟨γ,_,_,g,_⟩
    · exact .inr ⟨_,R5TRJoined.defined f,⟨cleared v tok cur (e.trans g) seed⟩⟩
    exact .inr ⟨_,R5TRExtraStart.Core.R5TRNeighbors.poolDefined T.w _ _ γ,⟨oldRead d v tok cur (e.trans g) test⟩⟩
  exact .inl ⟨T.H,fun x h => (any ⟨x,h⟩).elim,fun x _ _ _ h => (any ⟨x,h⟩).elim⟩

def children (d : Actual T) (v : Chosen G T.P ρ.mothers q) (tok : G.edge (tokens T.W T.F) Q τ)
    (seed : PaidClosed T q) (test : Earlier T q) : Children G (P₀) where
  letters := (keys T q).alphabet
  defined := (keys T q).defined
  linear := (keys T q).linear
  groups := prices G (colors T.D) 4
  paid := pricesPaid T.w (colorsPaid T.D) 4
  parts := parts G
  cover := by
    intro x h
    exact ⟨price G x,priced h.1 G.zero 4,
      (graphAt G (E:=fun z x => price G x = z) (partsLow G) _ _).mpr rfl⟩
  priority := by
    rintro b c x y _ _ hx hy e g ⟨i,win⟩
    rw [←same (T:=T) (q:=q) ⟨hx,e⟩,←same (T:=T) (q:=q) ⟨hy,g⟩]
    exact monotone win 4
  source := fun b _ => source d v tok seed test b

/-- 给定闭子起点和首切旧名比较的通用接口。 -/
def bodyOfRoots (d : Actual T) (v : Chosen G T.P ρ.mothers q) (tok : G.edge (tokens T.W T.F) Q τ)
    (seed : Roots T q) (test : Earlier T q) : Body G (selected G ρ.mothers q) (P₀) :=
  ⟨children d v tok (paidOfRoots seed) test,rows d.tail v⟩

theorem readbackOfBody (v : Chosen G T.P ρ.mothers q)
    (h : Body G (selected G ρ.mothers q) (P₀)) : Bad G (P₀) := by
  have defn : ρ.mothers.Defined := by
    rw [Span.mothers,←R5TRExtraStart.Port.R5TRAssembly.Page.rowAt ρ.sound]
    exact R5TRTerminal.Initial.defined _ _ _
  exact R5TRTerminal.readback T.w defn
    (R5TRExtraStart.Core.R5TRNeighbors.poolDefined T.w _ _ _) v.1 h

section Actual
open R5TRPropagate (event)
open R5TRBooks (BeforeCut)
variable (f : Frame path R) (facts : Facts M) (w : HasW G) (sch : RealClock.Scheme G)
local notation "B" => R5TRExtraStart.Core.R5TRAssembly.Start.actual f facts w sch
local notation "A₁" => Start.actual f facts w sch
local notation "old₀" => R5TRExtraStart.Port.R5TRMixed.old A₁
local notation "base₀" => R5TRExtraStart.Core.R5TRMixed.old B
/-- 自由首行要额外检验日志初址确实入选，不能从底图的 firstIff 直接略去。 -/
theorem freeActual :
    (∃ j e, (R5TRExtraStart.Port.R5TRJoined.row A₁ (free G (G.numeral G.zero))).has (name G s b j e)) ↔
    ∃ a, Closed f s a ∧ Step f s a b ∧ ∃ i,
      record G s a = R5TRJoined.root G (G.col (R5TRExtraStart.Core.R5TRJoined.chosen B).choose i) := by
  have ht : (axis (A₁).W).has (free G (G.numeral G.zero)) := .inl ⟨_,rfl,rfl⟩
  constructor
  · rintro ⟨j,e,v⟩
    obtain ⟨_,g⟩ := (R5TRExtraStart.rowAt A₁ ht _).mp v
    rw [aliasMother] at g
    obtain ⟨raw,seed⟩ := (R5TRExtraStart.Core.R5TRClosedSelect.writesAt B _ _).mp g
    obtain ⟨_,r,h,past⟩ := (R5TRExtraLog.chartAt (B).writes ht).mp raw
    have init := R5TRExtraStart.Core.R5TRClosedSelect.backGrow r h seed
    obtain ⟨_,L,D,A,_,_,rfl,y,_,_,st,_⟩ := h
    obtain ⟨rfl,rfl,_⟩ := motherInj y
    rcases past with ⟨⟨_,_,_,_,eq⟩,_⟩|⟨_,_,_,l⟩
    · have zero : L = 0 := (dataInj (motherInj eq).2.2).1.trans (f.p.zero.trans R.z)
      subst L
      obtain ⟨_,_,_,_,log,w,hit⟩ := init
      obtain ⟨rfl,_,d⟩ := motherInj w
      obtain ⟨_,rfl,_⟩ := dataInj d
      exact ⟨_,log.1,st,hit⟩
    exact (R5TRPrice.noFree (B).W l).elim
  rintro ⟨a,cl,st,h⟩
  obtain ⟨E,C,l,first,last,_,g⟩ := R5TRExtraLog.firstEdge facts (B).writes ht cl st
  obtain ⟨c,_,src,_⟩ := st
  refine ⟨limit R c,data G (R.M.S 0) E C,(R5TRExtraStart.rowAt A₁ ht _).mpr ⟨⟨_,_,_,_,rfl,src⟩,?_⟩⟩
  rw [aliasMother]
  exact (R5TRExtraStart.Core.R5TRClosedSelect.writesAt B _ _).mpr
    ⟨g,_,_,_,_,l,by rw [last],by rw [first]; exact h⟩


/-- 两张表都用扩展实写。仅在筛后域中使用底表的物理严格差。 -/
theorem pool_iff (γ x : M.R) : (old₀ γ).has x ↔
    (base₀ γ).has x ∧ R5TRExtraStart.Core.R5TRClosedSelect.Seeded B (G.col x G.zero) := by
  change BeforeCut (B).W (R5TRExtraStart.Core.R5TRClosedSelect.writes B) f (A₁).H (event G G.zero false) x ∧ _ ↔
    (BeforeCut (B).W (B).F f (B).H (event G G.zero false) x ∧ _) ∧ _
  rw [R5TRExtraStart.Core.R5TRBooks.firstBefore w,R5TRExtraStart.Core.R5TRBooks.firstBefore w,
    R5TRExtraStart.Core.R5TRClosedSelect.domainIff]
  exact ⟨fun ⟨⟨d,r⟩,t⟩ => ⟨⟨d,t⟩,r⟩,fun ⟨⟨d,t⟩,r⟩ => ⟨⟨d,r⟩,t⟩⟩

theorem strict (h : R5TRExtraStart.Port.R5TRMixed.Prior A₁ q γ x y)
    (hx : (old₀ γ).has x) (hy : (old₀ γ).has y) : (old₀ γ).lt x y := by
  have p : R5TRExtraStart.Core.R5TRMixed.Prior B q γ x y := h
  exact R5TRExtraStart.Core.R5TRMixed.priorStrict (R5TRExtraStart.Core.R5TRJoined.actual f facts w sch) p
    ((pool_iff f facts w sch γ x).mp hx).1 ((pool_iff f facts w sch γ y).mp hy).1

theorem earlier (q : M.R) : Earlier A₁ q :=
  fun _ _ _ h hx hy _ => strict f facts w sch h hx hy

variable {stage : Stage G} {state : R5TRExtraStart.Port.R5TRAssembly.Program.State
  (Start.actual f facts w sch) stage}

/-- 任意带有真实末母列的 Span 即可，毋须先构造 Trace。 -/
def spanBody {r : Span (Start.actual f facts w sch)} (v : Chosen G (A₁).P r.mothers q)
    (tok : G.edge (tokens (A₁).W (A₁).F) Q τ) :
    Body G (selected G r.mothers q) (R5TRExtraStart.bottom A₁ Q τ) :=
  bodyOfRoots (R5TRExtraStart.Port.R5TRJoined.actual f facts w sch) v tok
    (R5TRExtraStart.Port.R5TRFinalAssembly.terminalRoots (r:=r) (R5TRExtraStart.seeded f facts w sch) v)
    (earlier f facts w sch q)

/-- 耗尽母列直接读回新申请行，无额外筛选、分离或有界性假设。 -/
def body (v : Chosen G (A₁).P state.r.mothers q)
    (tok : G.edge (tokens (A₁).W (A₁).F) Q τ) :
    Body G (selected G state.r.mothers q) (R5TRExtraStart.bottom A₁ Q τ) :=
  spanBody f facts w sch (r:=state.r) v tok

theorem bad (v : Chosen G (A₁).P state.r.mothers q)
    (tok : G.edge (tokens (A₁).W (A₁).F) Q τ) : Bad G (R5TRExtraStart.bottom A₁ Q τ) :=
  readbackOfBody v (body f facts w sch (state:=state) v tok)

/-- 首切纤维按原比较读出同一坏列，不需要任何 Run.Book。 -/
theorem fibreBad (v : Chosen G (A₁).P state.r.mothers q)
    (tok : G.edge (tokens (A₁).W (A₁).F) Q τ) :
    Bad G (((A₁).B σ).fibres.row (event G G.zero false)) := by
  have eq : ((A₁).B σ).fibres.row (event G G.zero false) = R5TRExtraStart.bottom A₁ Q τ :=
    R5TRExtraStart.Core.R5TRBooks.fibreAt (A₁).W (A₁).F f w (A₁).cmp (A₁).H _ _
  rw [eq]
  exact bad f facts w sch (state:=state) v tok

theorem readback (v : Chosen G (A₁).P state.r.mothers q) :
    ∃! t, G.edge (tokens (A₁).W (A₁).F) Q t ∧ Bad G (R5TRExtraStart.bottom A₁ Q t) := by
  obtain ⟨t,h,u⟩ := state.r.token v
  exact ⟨t,⟨h,bad f facts w sch (state:=state) v h⟩,fun _ w => u _ w.1⟩
end Actual

/-- 沿同一域的比较等价传递 Body，不要求两域之外的比较相同。 -/
def transport {B C : Axis M} (h : Body G A B) (mem : ∀ x, B.has x ↔ C.has x)
    (cmp : ∀ x y, B.has x → B.has y → B.lt x y → C.lt x y) : Body G A C where
  children := {h.children with
    source := by
      intro b hb
      rcases h.children.source b hb with p|a
      · obtain ⟨g⟩ := p
        refine .inl ⟨g.graph,?_,?_⟩
        · intro x hx
          obtain ⟨z,m,e⟩ := g.total x hx
          exact ⟨z,(mem z).mp m,e⟩
        intro x y u v l r d i j a t
        have m := (mem u).mpr i
        have n := (mem v).mpr j
        exact cmp u v m n (g.strict x y u v l r d m n a t)
      exact .inr a }
  blocks := h.blocks

def poolBodyOf {S : Sheet f facts} (hw : S.W = T.W) (hf : S.F = T.F) (d : Actual T)
    (tok : G.edge (tokens T.W T.F) Q τ) (h : Body G A (P₀)) : Body G A ((pool S).row q) := by
  have sig : G.edge (tokens S.W S.F) Q τ := by rw [hw,hf]; exact tok
  rw [poolAt sig]
  refine transport h (fun x => ?_) ?_
  · rw [R5TRExtraStart.bottomAt,row,hf]
  intro x y l r lt
  obtain ⟨_,a,_⟩ := terminalRead l
  obtain ⟨_,b,_⟩ := terminalRead r
  change G.edge (R5TRExtraOrder.cmp f S.W facts) _ _
  rw [hw]
  exact (R5TRExtraOrder.edge facts a b).mpr ((compareBottom d l r a b).mp lt)

variable (f : Frame path R) (facts : Facts M) (w : HasW G) (sch : RealClock.Scheme G)
local notation "A₁" => Start.actual f facts w sch
variable {stage : Stage G} {state : R5TRExtraStart.Port.R5TRAssembly.Program.State
  (Start.actual f facts w sch) stage}

def poolBody (S : Sheet f facts) (hw : S.W = (A₁).W) (hf : S.F = (A₁).F)
    (v : Chosen G (A₁).P state.r.mothers q) (tok : G.edge (tokens (A₁).W (A₁).F) Q τ) :
    Body G (selected G state.r.mothers q) ((pool S).row q) :=
  poolBodyOf hw hf (R5TRExtraStart.Port.R5TRJoined.actual f facts w sch) tok
    (body f facts w sch (state:=state) v tok)
end
end R5TRExtraBody
