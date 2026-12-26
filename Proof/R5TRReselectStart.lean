import R5TRReselectStartPort
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5000
namespace R5TRReselectStart
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks R5TRHigher
open R5TRAssembly (base)
open Port.R5TRAssembly (Start Program)
open Port.R5TRFinalAssembly (Ordinary TerminalAt)
open Port.R5TRCursor (program)
open R5TRClosedSelect (Seeded alternative)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R) (facts : Facts M)
  (w : HasW G) (sch : RealClock.Scheme G)
local notation "T" => R5TRAssembly.Start.actual f facts w sch
local notation "A" => Start.actual f facts w sch
local notation "J" => program A

/-- 选择表、重选列和首池是同一组数据。 -/
theorem first : Port.R5TRPage.firstPool A = R5TRClosedSelect.initial T ∧
    (A).H = (alternative f facts w sch).choose ∧
    Chosen G (A).P (Port.R5TRPage.firstPool A) (alternative f facts w sch).choose_spec.choose ∧
    ∀ i, Picked (G:=G) (A).H (event G G.zero false) (free G (G.numeral G.zero))
      (G.col (alternative f facts w sch).choose_spec.choose i) := by
  have h : Port.R5TRPage.firstPool A = R5TRClosedSelect.initial T :=
    Port.R5TRAssembly.firstEq f facts w sch
  rw [h]
  have p := (alternative f facts w sch).choose_spec.choose_spec
  exact ⟨rfl,rfl,p.2.1,p.2.2.1⟩

theorem seeded : ∀ p, M.upper p (A).U → Seeded T p :=
  fun p h => (R5TRClosedSelect.writeIff.mp ((A).written p h)).2

theorem ordinary : Ordinary A := by
  intro i _ s u _ q off v x y loc pair
  have family := (A).family (u.r.sub u.projects) off
  exact R5TRClosedSelect.selected (a:=T) (fun j => seeded f facts w sch _ (family j)) loc pair

/-- 结论用原层的 Physical 和原模型的 Lower。 -/
theorem step (i : ℕ) (hi : i < m-1) (s : Stage G)
    (done : (J).plan.Done (base G) i s) :
    ((J).plan.rows i s).FiniteRows ∧ Nonempty (f.Physical i ((J).plan.rows i s)) ∧
      Lower (M:=M) ((J).plan.rule i s) :=
  Port.R5TRFinalAssembly.step (ordinary f facts w sch) i hi s done

/-- 由原时钟运行到指定层，保留该层的实际轨迹与同一个状态。 -/
theorem through (n : ℕ) (hi : n ≤ m-1) :
    ∃ s, (J).plan.Done (base G) n s ∧ ∃ u, (J).Trace n s u ∧
      History (J).plan (base G) n s u.r.p.axis ∧
      ∀ t, u.r.p.axis.has t → ∃ b, (names (A).W).has b ∧
        Bad G (Port.R5TRAssembly.Page.row u.r.p A t b) := by
  obtain ⟨s,v,_⟩ := (J).plan.through sch w n (base G) (namesPaid (A).W) (pointPaid G) (by
    intro j l t d _
    obtain ⟨r,⟨p⟩,y⟩ := step f facts w sch j (l.trans_le hi) t d
    exact ⟨r,⟨(f.layer facts p).receipt (falls path facts)⟩,y⟩)
  obtain ⟨u,tr⟩ := Port.R5TRFinalAssembly.reached (ordinary f facts w sch) v hi
  exact ⟨s,v,u,tr,Port.R5TRAssembly.Program.history tr,fun _ h =>
    Port.R5TRPage.badAt rfl tr (Port.badFirst f facts w sch) h⟩

theorem last (hm : 2 ≤ m) :
    ∃ s, (J).plan.Done (base G) (m-1) s ∧ ∃ u, (J).Trace (m-1) s u ∧
      ∃! q, Chosen G (A).P u.r.mothers q := by
  obtain ⟨s,v,u,tr,_⟩ := through f facts w sch (m-1) le_rfl
  exact ⟨s,v,u,tr,Port.R5TRPage.chosen hm rfl tr (Port.badFirst f facts w sch)⟩

def construction (hm : 2 ≤ m) (terminal : TerminalAt A) : f.Construction :=
  Port.R5TRFinalAssembly.construction f facts w sch hm ⟨ordinary f facts w sch,terminal⟩

open Port.R5TRFinalAssembly (MixedTerminal BodyAt)
open Port.R5TRMixed (Prior Roots)
open Port.R5TRSiblingBound (Site Near Branch Empty Separates)
open R5TRAssembly.Request (allSlots)
local notation "old₀" => Port.R5TRMixed.old A
local notation "pool₀" => Port.R5TRAssembly.Request.pool A
local notation "mix₀" => Port.R5TRSibling.pool A
variable {s : Stage G} {u : Program.State (Start.actual f facts w sch) s} {q tok : M.R}

theorem terminalRoots (v : Chosen G (A).P u.r.mothers q) : Roots A q :=
  Port.R5TRFinalAssembly.terminalRoots (r:=u.r) (seeded f facts w sch) v

theorem ofMixed (hm : 2 ≤ m) (terminal : MixedTerminal A) : TerminalAt A :=
  (Port.R5TRFinalAssembly.ofSeededMixed f facts w sch hm (seeded f facts w sch) terminal).terminal

def Obstacle (u : Program.State (Start.actual f facts w sch) s) (q tok : M.R) :=
    (∃ γ x y, Prior A q γ x y ∧ (old₀ γ).has x ∧ (old₀ γ).has y ∧
      Bad G (old₀ γ) ∧ ¬ (old₀ γ).lt x y) ∨
    (¬ Separates u.r q tok ∧ ¬ R5TRSibling.Bounded f q ∧
      (∀ b, ¬ Nonempty (Port.R5TRSibling.Proxies u.r q tok b)) ∧ ¬ R5TRSiblingBound.Short f q ∧
      ∃ z b, Chosen G (Port.R5TRSibling.tie A) ((mix₀).row q) z ∧ Branch A q tok b ∧
        (∃ d, ∀ x, ((pool₀).row q).has x → ¬ Near A b x d) ∧
        ∀ c, ∃ k, ∀ n, k < n → (∀ j, Empty A q (G.col z n) (G.col z j)) ∧
          ∃ i a l, c < i ∧ c < a ∧ c < l ∧ Site u.r q tok b (G.col z n) i a l ∧
            Near A b (G.col z n) c)

/-- 一条真实末迹及其选列足以定位终级障碍。第一支是同名旧池上缺严格差的具体
一对，第二支是同一条混合下降列上的无界物理见证。 -/
theorem fork (hm : 2 ≤ m) (tr : (J).Trace (m-1) s u)
    (v : Chosen G (A).P u.r.mothers q) (t : G.edge (tokens (A).W (A).F) (allSlots G q) tok) :
    Obstacle f facts w sch u q tok := by
  by_cases e : Port.R5TRMixed.Earlier A q
  · have body := Port.R5TRMixed.body (Port.R5TRJoined.actual f facts w sch) v t
      (terminalRoots f facts w sch (u:=u) v) e
    exact .inr (Port.R5TRSiblingBound.obstruction hm tr v t body)
  left
  unfold Port.R5TRMixed.Earlier at e
  push Not at e
  exact e

/-- 所有量词仍在给定反轨迹的同一模型上。不另假定末迹、所选列或发令。 -/
theorem frontier (hm : 2 ≤ m) :
    ∃ s, (J).plan.Done (base G) (m-1) s ∧ ∃ u, (J).Trace (m-1) s u ∧
    ∃ q tok, Chosen G (A).P u.r.mothers q ∧ G.edge (tokens (A).W (A).F) (allSlots G q) tok ∧
      Roots A q ∧ ¬ (pool₀).bad q ∧ ¬ BodyAt u.r q tok ∧ Obstacle f facts w sch u q tok := by
  obtain ⟨s,done,u,tr,q,v,_⟩ := last f facts w sch hm
  obtain ⟨tok,t,_⟩ := u.r.token v
  have good := Port.R5TRSiblingBound.oldGood hm tr v t
  exact ⟨s,done,u,tr,q,tok,v,t,terminalRoots f facts w sch (u:=u) v,good,
    fun b => good (Port.R5TRFinalAssembly.readback (Port.R5TRJoined.actual f facts w sch) v t b),
    fork f facts w sch hm tr v t⟩

theorem noTerminal (hm : 2 ≤ m) : ¬ TerminalAt A := by
  obtain ⟨s,_,u,tr,q,tok,v,t,_,_,h,_⟩ := frontier f facts w sch hm
  exact fun k => h (k s u tr q v tok t)

def Inputs := ∀ m, 2 ≤ m → ∀ (M : Model) (G : Ground M),
  ∀ (sch : RealClock.Scheme G) (w : HasW G) (facts : Facts M) (path : R5TRClock.Path m G),
  ∀ [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R),
  TerminalAt (Start.actual f facts w sch)

theorem perSeed (h : Inputs) : PerSeed := by
  apply R5TRAlignment.perSeed
  intro n hn N K scheme has facts path inst z R frame
  exact ⟨construction frame facts has scheme hn (h n hn N K scheme has facts path frame)⟩

theorem upper_checked (h : Inputs) : R5AdmissibleDomain.B (perSeed h).globalWO <
    OmegaY.PTO.Gap.Thin.Bare.pto R5UpperEnumeration.UNamed :=
  R5TranslateCombined.Eval.upper_checked (perSeed h)

def MixedInputs := ∀ m, 2 ≤ m → ∀ (M : Model) (G : Ground M),
  ∀ (sch : RealClock.Scheme G) (w : HasW G) (facts : Facts M) (path : R5TRClock.Path m G),
  ∀ [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R),
  MixedTerminal (Start.actual f facts w sch)

theorem mixed (h : MixedInputs) : Inputs := by
  intro n hn N K scheme has facts path inst z R frame
  exact ofMixed frame facts has scheme hn (h n hn N K scheme has facts path frame)

theorem upperOfMixed (h : MixedInputs) : R5AdmissibleDomain.B (perSeed (mixed h)).globalWO <
    OmegaY.PTO.Gap.Thin.Bare.pto R5UpperEnumeration.UNamed := upper_checked (mixed h)
end
end R5TRReselectStart
