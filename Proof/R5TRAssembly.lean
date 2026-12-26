import R5TRAssemblyEnd
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
namespace R5TRAssembly
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRHigher R5TRBooks
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {W : Window G} {F H L S : M.F} {P : Axis M} {facts : Facts M} {n : ℕ} {q tok : M.R}
namespace Program
variable {a : Start f facts} (J : Program a)

def Final := ∀ s (u : State a s), J.Trace (m-1) s u → Nonempty (u.r.End s.colors)

open scoped Classical in
def lastRows (s : Stage G) : LastRows G :=
  if h : ∃ u, J.Trace (m-1) s u then h.choose.r.rows else (Span.start a).rows

theorem finish (hm : 2 ≤ m) (h : J.Checks) (e : J.Final) (s : Stage G)
    (d : J.plan.Done (base G) (m-1) s) (_ : Paid s.colors) : LastLaws (readings path) m (J.lastRows s) := by
  have v := reached h d le_rfl
  rw [lastRows,dif_pos v]
  obtain ⟨b⟩ := e _ _ v.choose_spec
  exact Span.laws b hm

def construction (hm : 2 ≤ m) (h : J.Checks) (e : J.Final) : f.Construction :=
  ⟨J.plan,base G,J.lastRows,namesPaid a.W,pointPaid G,step h,J.finish hm h e⟩

theorem stop (hm : 2 ≤ m) (sch : RealClock.Scheme G) (h : J.Checks) (e : J.Final) : False :=
  stopPath hm sch a.w (f.laws facts (J.construction hm h e))
end Program

theorem perSeed (tests : ∀ m, 2 ≤ m → ∀ (M : Model) (G : Ground M),
    ∀ (sch : RealClock.Scheme G) (w : HasW G) (facts : Facts M) (path : R5TRClock.Path m G),
    ∀ [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R),
    ∃ J : Program (Start.actual f facts w sch), J.Checks ∧ J.Final) : PerSeed := by
  apply R5TRAlignment.perSeed
  intro n h N K sch w facts a inst z B g
  obtain ⟨J,d,e⟩ := tests n h N K sch w facts a g
  exact ⟨J.construction h d e⟩
end
end R5TRAssembly
