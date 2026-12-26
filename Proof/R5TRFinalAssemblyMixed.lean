import R5TRFinalAssemblyLocal
import R5TRMixedBody
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
namespace R5TRFinalAssembly
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks R5TRAssembly
open R5TRNeighbors R5TRJoined R5TRHigher
open R5TRCursor (program)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}
  {a : Start f facts} {q tok : M.R} {n : ℕ} {S : M.F}
  {s : Stage G} {u : Program.State a s}
open Request (allSlots)
open R5TRSiblingBound (Separates)
open R5TRClosedSelect (Seeded rowChosen choice)

/-- 全槽所选列的每个母号都在原母集中。这里不要求全槽请求是普通呈示。 -/
theorem terminalRoots {r : Span a} (seed : ∀ p, M.upper p a.U → Seeded a p)
    (v : Chosen G a.P r.mothers q) : R5TRMixed.Roots a q := by
  apply R5TRMixed.rootsOfSeeded
  intro i
  have mem := r.family v (G.pack i G.zero)
  rw [Request.motherAt,Ground.pack,G.ar.raw.left_pair] at mem
  exact seed _ mem

theorem separatesOfProxies {r : Span a} (d : Actual a) (ch : Chosen G a.P r.mothers q)
    (sign : G.edge (tokens a.W a.F) (allSlots G q) tok)
    (cover : R5TRSibling.Bounded f q ∨ ∃ b, Nonempty (R5TRSibling.Proxies r q tok b)) :
    Separates r q tok :=
  R5TRSiblingBound.separates r sign (R5TRSiblingBound.prior d ch cover)

def MixedTerminal (a : Start f facts) :=
  ∀ s (u : Program.State a s), (program a).Trace (m-1) s u →
    ∀ q, Chosen G a.P u.r.mothers q → R5TRMixed.Earlier a q ∧
      ∀ tok, G.edge (tokens a.W a.F) (allSlots G q) tok → Separates u.r q tok

variable (f) (facts) (w : HasW G) (sch : RealClock.Scheme G)
local notation "T₀" => Start.actual f facts w sch

theorem seededOfFreeTest (test : FreeTest f facts w sch) : ∀ p, M.upper p (T₀).U → Seeded T₀ p := by
  have orig := (rowChosen f facts w sch).choose_spec.1
  have seed := (choice f facts w sch).choose_spec.1
  have stay := (R5TRClosedSelect.preservation orig seed).mpr test
  intro p mem
  obtain ⟨j,_,_,_,_,_,_,_,_,_,_,_,iff⟩ := originOfMother orig mem
  exact iff.mpr (stay j)

/-- 若已知原选域母号的日志第零址命中闭根列，无需比较两条首池极小列。 -/
theorem ofSeededMixed (hm : 2 ≤ m) (seed : ∀ p, M.upper p (T₀).U → Seeded T₀ p)
    (terminal : MixedTerminal T₀) : LocalInputs T₀ := by
  refine ⟨ofMothers seed,?_⟩
  intro s u tr q v tok sign
  obtain ⟨earlier,sep⟩ := terminal s u tr q v
  have d := actual f facts w sch
  exact ofSeparates hm d tr v sign (R5TRMixed.body d v sign (terminalRoots seed v) earlier) (sep tok sign)

/-- 一次自由首池检验同时供应普通段和终级的闭分支。 -/
structure MixedInputs : Prop where
  free : FreeTest f facts w sch
  terminal : MixedTerminal T₀

theorem ofMixed (hm : 2 ≤ m) (h : MixedInputs f facts w sch) : LocalInputs T₀ :=
  ofSeededMixed f facts w sch hm (seededOfFreeTest f facts w sch h.free) h.terminal

def MixedAll := ∀ m, 2 ≤ m → ∀ (M : Model) (G : Ground M),
  ∀ (sch : RealClock.Scheme G) (w : HasW G) (facts : Facts M) (path : R5TRClock.Path m G),
  ∀ [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R),
  MixedInputs f facts w sch

theorem inputsOfMixed (h : MixedAll) : Inputs := by
  intro n hn N K scheme has facts path inst z R frame
  exact ofMixed frame facts has scheme hn (h n hn N K scheme has facts path frame)

theorem seedOfMixed (h : MixedAll) : PerSeed := perSeed (inputsOfMixed h)

theorem upperOfMixed (h : MixedAll) : R5AdmissibleDomain.B (seedOfMixed h).globalWO <
    OmegaY.PTO.Gap.Thin.Bare.pto R5UpperEnumeration.UNamed := upper_checked (inputsOfMixed h)
end
end R5TRFinalAssembly
