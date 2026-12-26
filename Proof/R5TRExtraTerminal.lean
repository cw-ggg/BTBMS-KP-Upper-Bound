import R5TRExtraTerminalBook
import R5TRExtraStartJoin
import R5TRExtraBody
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
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R) (facts : Facts M)
  (w : HasW G) (sch : RealClock.Scheme G)
local notation "A" => Start.actual f facts w sch
local notation "J" => program A
variable {s : Stage G} {u : Program.State (Start.actual f facts w sch) s} {q tok : M.R}
local notation "Q" => allSlots G q
local notation "σ" => G.pair Q tok

/-- 由末迹生成一份代码，固定实际程序轴、颜色轴、签名、字典及全部测试。 -/
theorem book (tr : (J).Trace (m-1) s u) (v : Chosen G (A).P u.r.mothers q) (t : G.edge (tokens (A).W (A).F) Q tok)
    (one : (A).Exit Q tok) (out : Port.R5TRDictionary.Exit u σ) :
    ∃ c, Made A (m-1) s u c ∧ u.r.Tests c σ s.colors (m-1) ∧
      (u.r.run c σ).axis = u.r.p.axis ∧
      Run.Book f (table A σ) (u.r.run c σ) (A).D (sum G (point G) s.colors) (m-1) := by
  obtain ⟨c,made⟩ := Port.R5TRCursor.made tr
  exact ⟨c,made,(tests_iff rfl made).mpr out,rfl,(book_iff rfl made v t).mpr ⟨one,out⟩⟩

/-- 同一请求和令牌的扩表读回与实际账簿矛盾。 -/
theorem conflict (hm : 2 ≤ m) (tr : (J).Trace (m-1) s u) (v : Chosen G (A).P u.r.mothers q) (t : G.edge (tokens (A).W (A).F) Q tok)
    (one : (A).Exit Q tok) (out : Port.R5TRDictionary.Exit u σ) : False := by
  obtain ⟨_,_,_,_,h⟩ := book f facts w sch tr v t one out
  have defn : u.r.mothers.Defined := by
    rw [Span.mothers,←Port.R5TRAssembly.Page.rowAt u.r.sound]
    exact R5TRTerminal.Initial.defined _ _ _
  exact R5TRExtraPropagate.noBody f facts w sch hm t h defn v.1
    ⟨R5TRExtraBody.poolBody f facts w sch (state:=u) (R5TRExtraPropagate.sheet A) rfl rfl v t⟩

/-- 任一末迹必有这一对唯一实参。两项换标在这同一对实参上不能同时成立。 -/
theorem fault (hm : 2 ≤ m) (tr : (J).Trace (m-1) s u) :
    ∃! q, Chosen G (A).P u.r.mothers q ∧ ∃! tok,
      G.edge (tokens (A).W (A).F) (allSlots G q) tok ∧
      Bad G (bottom A (allSlots G q) tok) ∧
      (¬ (A).Exit (allSlots G q) tok ∨
        ¬ Port.R5TRDictionary.Exit u (G.pair (allSlots G q) tok)) := by
  obtain ⟨⟨q,v,l⟩,family⟩ := everyLast f facts w sch hm tr
  obtain ⟨tok,t,k⟩ := (family q v).2
  refine ⟨q,⟨v,tok,⟨t,R5TRExtraBody.bad f facts w sch (state:=u) v t,?_⟩,
    fun _ g => k _ g.1⟩,fun _ g => l _ g.1⟩
  exact or_iff_not_imp_left.mpr fun yes => conflict f facts w sch hm tr v t (not_not.mp yes)

/-- 两个端口都只量化已达的末迹、所选列和真令牌。正级可使用裸页出口。 -/
def Bare := ∀ s (u : Program.State A s), (J).Trace (m-1) s u →
  ∀ q, Chosen G (A).P u.r.mothers q → ∀ tok,
    G.edge (tokens (A).W (A).F) (allSlots G q) tok → (A).Exit (allSlots G q) tok

def Page := ∀ s (u : Program.State A s), (J).Trace (m-1) s u →
  ∀ q, Chosen G (A).P u.r.mothers q → ∀ tok,
    G.edge (tokens (A).W (A).F) (allSlots G q) tok → (A).Exit (allSlots G q) tok →
      Port.R5TRDictionary.Exit u (G.pair (allSlots G q) tok)

theorem noTrace (hm : 2 ≤ m) (bare : Bare f facts w sch) (page : Page f facts w sch) :
    ¬ (J).Trace (m-1) s u := by
  intro tr
  obtain ⟨⟨q,v,_⟩,all⟩ := everyLast f facts w sch hm tr
  obtain ⟨tok,t,_⟩ := (all q v).2
  have one := bare s u tr q v tok t
  exact conflict f facts w sch hm tr v t one (page s u tr q v tok t one)

/-- 不要求普通段检查时，两项末级换标迫使普通段出现实障碍。 -/
theorem blocked (hm : 2 ≤ m) (bare : Bare f facts w sch) (page : Page f facts w sch) :
    Blocked f facts w sch (m-1) := by
  refine (frontier f facts w sch hm).resolve_left ?_
  rintro ⟨_,_,_,tr,_⟩
  exact noTrace f facts w sch hm bare page tr

/-- 普通段只在首次不可支付的下降请求上检查三项。 -/
theorem stop (hm : 2 ≤ m) (old : OldCheck f facts w sch) (bare : BareCheck f facts w sch)
    (page : PageCheck f facts w sch) (lastBare : Bare f facts w sch) (lastPage : Page f facts w sch) :
    False := by
  obtain ⟨_,_,_,tr,_⟩ := lastOfChecks f facts w sch hm old bare page
  exact noTrace f facts w sch hm lastBare lastPage tr
end
end R5TRExtraTerminal
