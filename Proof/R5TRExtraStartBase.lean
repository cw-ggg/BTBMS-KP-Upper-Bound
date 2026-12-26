import R5TRExtraStartLift
set_option autoImplicit false
set_option maxHeartbeats 95000000
set_option maxRecDepth 12000
namespace R5TRExtraStart
run_elab liftDecls [`R5TRReselectStart.first,`R5TRReselectStart.Port.badFirst,
    `R5TRReselectStart.chart,`R5TRReselectStart.guardedLow,`R5TRReselectStart.read,
    `R5TRReselectStart.Port.R5TRAssembly.Start.writes,`R5TRReselectStart.Port.R5TRAssembly.Start.tails,
    `R5TRReselectStart.Port.R5TRAssembly.Start.price,`R5TRReselectStart.extend,
    `R5TRReselectStart.Port.R5TRAssembly.Start.written,`R5TRReselectStart.Port.R5TRAssembly.Start.D,
    `R5TRReselectStart.Port.R5TRAssembly.Start.cmp,`R5TRReselectStart.Port.R5TRAssembly.Start.bottomCmp,
    `R5TRReselectStart.Port.R5TRRegistration.chartRegistered,`R5TRSibling.readOld]
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks
open R5TRAssembly.Request (allSlots)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {W : Window G} {F : M.F} {q tok p d : M.R} {i s a b : M.N}

theorem back (c : Gate f (axis W) F) : R5TRExtraOrder.Back W F f := by
  intro t y ht e
  obtain ⟨_,_,⟨s,n,D,B,U,A,rfl,rfl,pre,last,_⟩,prev⟩ := read c ht e
  refine ⟨s,n,U,A,D,B,rfl,(R5TRExtraLog.unpack f ((R5TRExtraLog.table_iff f _).mpr
    (Port.R5TRRegistration.chartRegistered c ht e))).chain,pre,last,?_⟩
  rcases prev with ⟨⟨_,_,_,_,u⟩,_⟩|⟨b,h,hb,lt⟩
  · exact .inl ((dataInj (motherInj u).2.2).1.trans (f.p.zero.trans R.z))
  exact .inr ⟨b,⟨hb,h⟩,lt⟩

theorem data (facts : Facts M) (c : Gate f (axis W) F) (h : Written G (axis W) F p) :
    (Core.R5TRFibres.frozen W f facts).data p = (R5TRSibling.dictionary W f facts).data p := by
  obtain ⟨_,ht,e⟩ := h
  exact (Core.R5TRSibling.readOld facts W (Port.R5TRRegistration.chartRegistered c ht e)).symm

local notation "Q" => allSlots G q
local notation "σ" => G.pair Q tok

theorem issue (facts : Facts M) (c : Gate f (axis W) F)
    (t : G.edge (tokens W F) Q tok) (eq : G.col (G.col q i) G.zero = mother G s a d)
    (link : Link R (f.p.stateAt s) b a) :
    ∃ e, G.edge F (stamp G σ) (mother G s b e) ∧
      R5TRExtraLog.Grow f (stamp G σ) (mother G s a d) (mother G s b e) := by
  obtain ⟨β,⟨hb,w⟩,lt⟩ := ((tokenAt _ _ _ _).mp t).1 (G.pack i G.zero)
  rw [R5TRAssembly.Request.motherAt,Ground.pack,G.ar.raw.left_pair,eq] at w
  have st := (step_iff f facts _ _ _).mpr link
  have z : R5TRExtraLog.Dispatch f s a b d σ := R5TRExtraLog.dispatchAll.mpr ⟨i,eq⟩
  obtain ⟨_,L,D,A,log,g⟩ := Port.R5TRRegistration.chartRegistered c hb w
  obtain ⟨rfl,rfl,rfl⟩ := motherInj g
  obtain ⟨E,B,_,last,pre,sig,v⟩ := extend facts c (stamped W _) log st
    (.inr ⟨_,rfl,z⟩) ⟨_,w,hb,lt⟩
  exact ⟨_,v,_,_,_,_,_,_,rfl,by rw [last],pre,sig,by rwa [last],by rw [last]; exact .inr ⟨_,rfl,z⟩⟩
end
end R5TRExtraStart
