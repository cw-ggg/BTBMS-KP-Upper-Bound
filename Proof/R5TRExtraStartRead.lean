import R5TRExtraStartProgram
set_option autoImplicit false
set_option maxHeartbeats 120000000
set_option maxRecDepth 12000
namespace R5TRExtraStart
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks
open R5WCode
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {N : Axis M} {W : Window G} {F : M.F} {i b s : M.N} {A tag y : M.R}
theorem extendOrd (facts : Facts M) (a : Gate f N F) (u : N.has tag)
    {s L D b : M.N} {A : M.R} (h : R5TRExtraLog.Log f s L D A)
    (e : Step f s (R.M.atIndex D L) b)
    (z : Issued f s (R.M.atIndex D L) b (R5TRRegistration.data G L D A) tag)
    (v : ∃ β, G.edge F β (mother G s (R.M.atIndex D L) (R5TRRegistration.data G L D A)) ∧ N.has β ∧ N.lt β tag) :
    ∃ E B, R5TRExtraLog.Log f s (R.M.S L) E B ∧ R.M.atIndex E (R.M.S L) = b ∧
      Prefix R G L E D B A ∧ G.col B L = tag ∧
      G.edge F tag (mother G s b (R5TRRegistration.data G (R.M.S L) E B)) := by
  apply extend facts a u h e _ v
  rcases z with z|⟨α,sig,g⟩
  · exact .inl z
  exact .inr ⟨_,sig,.inl g⟩
variable {L U : M.N}

/-- 重发即便发生在零址，也只用已实写日志的初址。 -/
theorem reissue (facts : Facts M) (chart : Gate f (axis W) F)
    (mem : (axis W).has tag)
    (e : G.edge F tag (mother G s (R.M.atIndex U L) (R5TRRegistration.data G L U A)))
    (lt : i < L) (step : Step f s (R.M.atIndex U i) b)
    (res : program pr_resolve R (R.pair b (program pr_number R (R.M.atIndex U L))) =
      R.S (R.M.atIndex U L)) :
    ∃ C V E B, Prefix R G (R.M.S i) U C A V ∧ (axis W).has (G.col A i) ∧
      G.edge F (G.col A i) (mother G s (R.M.atIndex U (R.M.S i)) (R5TRRegistration.data G (R.M.S i) C V)) ∧
      Prefix R G i U E A B ∧ R.M.atIndex E (R.M.S i) = b ∧ G.col B i = G.col A i ∧
      R5TRExtraLog.Log f s (R.M.S i) E B ∧ G.edge F (G.col A i) (mother G s b (R5TRRegistration.data G (R.M.S i) E B)) := by
  obtain ⟨_,_,c,_,atLog⟩ := chart
  obtain ⟨w,k⟩ := (atLog _ mem _ _ _ _ _).mp e
  obtain ⟨C,V,E,B,p,h,x,q,j,t,g,y⟩ := R5TRExtraLog.reissue facts (axisPaid W) c mem w lt step res
  exact ⟨C,V,E,B,p,h,(atLog _ h _ _ _ _ _).mpr ⟨x,by rw [p.1 0 (R.M.zero _)]; exact k⟩,
    q,j,t,g,(atLog _ h _ _ _ _ _).mpr ⟨y,by rw [q.1 0 (R.M.zero _)]; exact k⟩⟩
end
run_elab do
  liftDecls [`R5TRReselectStart.Port.R5TRRestore.freshNames,`R5TRReselectStart.Port.R5TRFibres.issue,`R5TRReselectStart.Port.R5TRRestore.send]
    [(`R5TRRegistration.Grow,`R5TRRegistration.Grow),(`R5TRRegistration.Issued,`R5TRRegistration.Issued),
     (`R5TRRegistration.Sent,`R5TRRegistration.Sent),(`R5TRReselectStart.extend,`R5TRExtraStart.extendOrd),
     (`R5TRFibres.Release,`R5TRFibres.Release),(`R5TRFibres.Release.eq_1,`R5TRFibres.Release.eq_1),
     (`R5TRFibres.issued,`R5TRFibres.issued),(`R5TRFibres.released,`R5TRFibres.released)]
end R5TRExtraStart
