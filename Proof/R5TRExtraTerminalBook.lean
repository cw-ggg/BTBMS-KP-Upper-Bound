import R5TRExtraStart
import R5TRExtraPropagateRoute
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 7500
namespace R5TRExtraTerminal
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks R5TRHigher
open R5TRExtraStart
open R5TRAssembly (Codes)
open R5TRAssembly.Request (allSlots)
open Port.R5TRAssembly (Start Program Span)
open Port.R5TRCursor (program Made)
open R5TRExtraPropagate (table)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}
  {a : Start f facts} {s : Stage G} {u : Program.State a s} {n : ℕ} {q tok α : M.R}
  {c : Codes G} {r : Span a}
local notation "Q" => allSlots G q
local notation "σ" => G.pair Q tok

/-- 末切标记依次回到正级和裸页的每个旧切。同一个别名在这两段都早于实签。 -/
theorem eligible (v : Chosen G a.P r.mothers q) (t : G.edge (tokens a.W a.F) Q tok) :
    Eligible (table a σ) (r.run c σ) Q := by
  intro i
  obtain ⟨j,h⟩ := r.picked v i
  let x := G.pair (Register.mom G Q i) (G.numeral j)
  have z := r.initMark r.lastAt.mem h
  have src := (Core.R5TRBooks.selectedBefore a.chart (endHere G) z).1
  have earlier {b : M.R} {k : M.N} (y : Core.R5TRBooks.Tag f x k b) :=
    R5TRExtraPropagate.earlier (back a.writes) t (j:=i) (R5TRBooks.sides G _ (G.numeral j)).1
      ((R5TRExtraPropagate.eqTag a src).mp y)
  refine ⟨j,?_,?_⟩
  · intro l hl
    have k : G.edge (selected a.W a.H) l x := by
      rcases R5TRPropagate.view G hl with rfl|⟨d,b,rfl⟩
      · exact z
      exact (selectedAt ..).mpr ((Core.R5TRBooks.selectedBefore a.chart (endHere G) z).2 _ hl (prior G d b))
    obtain ⟨b,y⟩ := Core.R5TRBooks.chosenTag a.chart hl ((selectedAt ..).mp k)
    exact ⟨k,b,(Core.R5TRBooks.onSheet a.W a.F f a.w a.cmp a.H a.P σ l x b).mpr
      ⟨Core.R5TRBooks.selectedBefore a.chart hl k,y⟩,earlier y⟩
  intro l hl
  have k : G.edge r.p.marks l x := by
    rcases r.lastAt.max _ hl with rfl|lt
    · exact h
    exact (r.sound.prev _ r.lastAt.mem _ h).1.2 _ hl lt
  obtain ⟨d,b,y⟩ := r.sound.prev _ hl _ k
  exact ⟨k,b,(r.label c σ _ _ _).mpr ⟨d,y⟩,earlier y⟩

/-- 由迹构造的同一份代码对每个签名通用。只剩相邻切的发送者条件。 -/
theorem tests_iff (real : a.L = Core.R5TRLastWord.L f a.W facts) (made : Made a n s u c) :
    u.r.Tests c α s.colors n ↔ Port.R5TRDictionary.Exit u α := by
  constructor
  · exact fun y l k z b e => y.exit l k z b e.2.1 ⟨e.1,e.2.2⟩
  exact fun out => ⟨made.prefixes α,Port.R5TRDictionary.dictionary real α,
    Port.R5TRDictionary.threshold made α,fun l k z b hl p => out l k z b ⟨p.1,hl,p.2⟩⟩

/-- 正级换标正是实账簿在同一切轴上的 sender 字段。 -/
theorem pageOfBook (h : Run.Book f (table a α) (u.r.run c α) a.D (sum G (point G) s.colors) n) :
    Port.R5TRDictionary.Exit u α := by
  intro l k z b adj old now lt
  have p := (u.r.label c α l z b).mpr now
  rw [←Port.R5TRAssembly.Page.fibreAt] at old
  have y := h.sender l k z b adj.2.1 ⟨adj.1,adj.2.2⟩ old p lt
  unfold Run.Sender at y
  change let E := (Port.R5TRAssembly.Page.full u.r.p a l).row b
         ¬Bad G E ∨ ∃ v i, Chosen G a.P E v ∧ E.lt z (G.col v i) ∧ a.P.lt z (G.col v i) at y
  rw [Port.R5TRAssembly.Page.fullAt] at y
  exact y

/-- 裸页账簿已能传递整条所选列，因此它不可能在下一切改成更早的标签。 -/
theorem bareOfBook (h : Table.Book f (table a (G.pair q tok))) : a.Exit q tok := by
  intro k w b _ _ _ chosen small lt _
  let β := G.pair q tok
  let T := table a β
  have eq (l) : T.fibres.row l = Core.R5TRBooks.Row a.W a.F f a.cmp a.H l (stamp G β) :=
    Core.R5TRBooks.fibreAt a.W a.F f a.w a.cmp a.H _ _
  have pick : Fusion.pick T.tie T.fibres (event G k true) w := by
    rw [Fusion.pick,eq]; exact chosen
  have carrier (i) : T.X (event G (R.S k) false) (G.col w i) := by
    have u := (h.finite k true).union w pick i
    exact (Core.R5TRBooks.beforeAt a.W a.F f a.w a.cmp a.H a.P β _ _).mpr
      ((Core.R5TRBooks.forward a.w a.chart k).mp ((selectedAt ..).mp u))
  obtain ⟨i,tag⟩ := small.1
  have mem : (T.fibres.row (event G (R.S k) false)).has (G.col w i) :=
    (Table.transfer facts h pick carrier).1 i
  rw [eq] at mem
  have e := Core.R5TRBooks.unique facts (Port.R5TRBooks.memHead a.W a.F f a.writes mem.1.1 tag)
    (Port.R5TRBooks.memHead a.W a.F f a.writes mem.1.1 mem.2)
  subst b
  exact ((namesPaid a.W).order.irrefl _ (.inr (stamped a.W _)) lt).elim

/-- 任意已达阶段都可检验。固定这份实迹的代码，账簿恰好需要两个出口。 -/
theorem book_iff (real : a.L = Core.R5TRLastWord.L f a.W facts) (made : Made a n s u c)
    (v : Chosen G a.P u.r.mothers q) (t : G.edge (tokens a.W a.F) Q tok) :
    Run.Book f (table a σ) (u.r.run c σ) a.D (sum G (point G) s.colors) n ↔
      a.Exit Q tok ∧ Port.R5TRDictionary.Exit u σ := by
  constructor
  · exact fun h => ⟨bareOfBook h.base,pageOfBook (u:=u) h⟩
  rintro ⟨one,out⟩
  have d := a.fields (u.r.family v) t one
  exact u.r.book c σ t rfl d.book ((tests_iff real made).mpr out) (eligible v t)
end
end R5TRExtraTerminal
