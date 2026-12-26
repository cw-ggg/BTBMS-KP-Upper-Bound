import R5TRClosedSelectRate
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRClosedSelect
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRFibres R5TRNeighbors R5TRAssembly
open R5TRJoined (root rootAt rate closed chosen below_iff Bounds)
open R5TRClosed (record)
open R5TRPropagate (event Register)
open R5TRBooks (domainAt)
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}
  {a : Start f facts} {q x y u p b : M.R} {s L D t : M.N} {A : M.R}
open R5TRClosed (firstPool pool)
open R5TRClosedKeys (addr headCol groupAt Alias)
open R5TRClosedList (Live)
variable {i j k : M.N}

/-- Different logs and different unused tails cannot change the seed. -/
theorem atStep {d : M.R} (write : Written G (axis a.W) a.F (mother G s t d))
    (cl : Closed f s L) (step : Step f s L t) (hit : G.col (physical a) i = record G s L) :
    Seeded a (mother G s t d) := by
  obtain ⟨tag,ht,w⟩ := write
  obtain ⟨_,n,E,B,g,e⟩ := chartRegistered a.writes ht w
  obtain ⟨rfl,tip,rfl⟩ := motherInj e
  obtain ⟨U,C,base,eq⟩ := beginLog f cl
  rw [←eq] at step
  obtain ⟨V,H,l,k,pre,_⟩ := base.push facts step (.inl ⟨G.numeral G.zero,rfl⟩)
  have h := (R5TROldColumn.samePath facts g l (tip.symm.trans k.symm)).2 0 (R.M.zero _)
  refine ⟨_,_,_,_,g,e,i,?_⟩
  rw [h,←pre.1 0 le_rfl,eq,←atPhysical,hit]

def initial (a : Start f facts) := R5TRClock.filter (firstPool a) (fun x => Seeded a (G.col x G.zero))

theorem initialLow (a : Start f facts) : (initial a).Defined := by
  have h : (firstPool a).Defined := by
    unfold R5TRClosed.firstPool
    rw [←Page.rowAt (Page.nakedSound a)]
    exact R5TRTerminal.Initial.defined _ _ _
  exact ⟨fun z => (h.has z).and ((G.col_def (real z) (Local.Num.const _)).unary (seededLow a)),h.lt⟩

theorem keepAlias (h : Live f (physical a) s t i) (mem : (firstPool a).has y)
    (al : Alias a s t i y) : (initial a).has y := by
  obtain ⟨d,rfl,_⟩ := al
  obtain ⟨j,hit⟩ := h.1.2
  rcases (R5TRClosed.direct a h.1.1 h.2).2.2.2.2 with ⟨_,_,_,no⟩|⟨step,_⟩
  · exact (no _ _ mem).elim
  refine ⟨mem,?_⟩
  dsimp only
  rw [aliasMother]
  have w := (R5TRClosed.memFirst a _).mp mem
  rw [aliasMother] at w
  exact atStep ⟨_,.inl ⟨_,rfl,rfl⟩,w.2⟩ h.1.1 step hit

end
end R5TRClosedSelect
