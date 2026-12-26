import R5TRJoinedEnd
import R5TranslateCombinedComplete
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace R5TRJoined
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks R5TRAssembly
open R5TRNeighbors
open R5TRSplit (Current)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}
  {a : Start f facts} {P B : Axis M} {q tok b : M.R} {n : ℕ} {S : M.F}
open R5TRCursor (program)

/-- Every ordinary request is on an actual trace, with selected mothers.
The all-slot terminal request is separate and need not be a presentation. -/
def Ordinary (a : Start f facts) :=
  ∀ i, i < m-1 → ∀ s (u : Program.State a s), (program a).Trace i s u →
    ∀ q, a.Offers i (a.mothersOf s) q → ∀ tok, G.edge (tokens a.W a.F) q tok →
      (∃ P B, ClosedPool f P B ∧ Bounds a P B q ∧ Reads a B q tok) ∧
      R5TRPrice.Caps a.W a.F f facts q tok ∧ (0 < i → R5TRDictionary.Exit u (G.pair q tok))

structure Residual (a : Start f facts) : Prop where
  ordinary : Ordinary a
  inner : Inner a
  terminal : ∀ s (u : Program.State a s), (program a).Trace (m-1) s u →
    ∀ q, Chosen G a.P u.r.mothers q → Last u q

theorem checks (hm : 2 ≤ m) (d : Actual a) (ord : Ordinary a) :
    (program a).Checks := by
  constructor
  · intro q r tok t
    obtain ⟨⟨_,_,p,h,k⟩,caps,_⟩ := ord 0 (by omega) _ _ .origin q r tok t
    exact ⟨pieces p (fun _ l => l) r t h k,gradeExit d (fun _ l => l) r caps⟩
  intro j hj s u tr q r tok t
  obtain ⟨⟨_,_,p,h,k⟩,caps,out⟩ := ord _ hj s u tr q r tok t
  have inc := u.r.sub u.projects
  exact ⟨pieces p inc r t h k,gradeExit d inc r caps,
    R5TRDictionary.tests d.tail tr (out (Nat.succ_pos _))⟩

theorem final (d : Actual a) (h : Residual a) : (program a).Final :=
  fun s u tr => finish d h.inner tr (h.terminal s u tr)

theorem stop (hm : 2 ≤ m) (sch : RealClock.Scheme G) (d : Actual a) (h : Residual a) : False :=
  (program a).stop hm sch (checks hm d h.ordinary) (final d h)

def Inputs := ∀ m, 2 ≤ m → ∀ (M : Model) (G : Ground M),
  ∀ (sch : RealClock.Scheme G) (w : HasW G) (facts : Facts M) (path : R5TRClock.Path m G),
  ∀ [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R),
  Residual (Start.actual f facts w sch)

theorem perSeed (h : Inputs) : PerSeed := by
  apply R5TRAssembly.perSeed
  intro n hn N K sch w facts path inst z R f
  have r := h n hn N K sch w facts path f
  have d := actual f facts w sch
  exact ⟨program _,checks hn d r.ordinary,final d r⟩

theorem upper (h : Inputs) :
    R5AdmissibleDomain.B (perSeed h).globalWO < OmegaY.PTO.Gap.Thin.Bare.pto R5UpperEnumeration.UNamed :=
  R5TranslateCombined.Eval.upper_checked (perSeed h)
end
end R5TRJoined
