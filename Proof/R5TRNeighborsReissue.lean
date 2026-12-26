import R5TRNeighborsOrigin
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 3000
namespace R5TRNeighbors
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
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R) {D : Frozen G}
  {W : Window G} {F : M.F} {p q x y : M.R} {n : ℕ} {i a H b J j l r k s t d z : M.N}

variable {f} {A tag : M.R} {L U : M.N}

/-- Keep the original range request and log up to its issuer. The new last
edge is a genuine step from that issuer to the deeper root. -/
theorem reissue (facts : Facts M) (chart : Chart G (axis W) (Update f) F)
    (mem : (axis W).has tag)
    (e : G.edge F tag (mother G s (R.M.atIndex U L) (data G L U A)))
    (lt : i < L) (step : Step f s (R.M.atIndex U i) b)
    (res : program pr_resolve R (R.pair b (program pr_number R (R.M.atIndex U L))) =
      R.S (R.M.atIndex U L)) :
    ∃ C V E B, Prefix R G (R.M.S i) U C A V ∧ (axis W).has (G.col A i) ∧
      G.edge F (G.col A i) (mother G s (R.M.atIndex U (R.M.S i)) (data G (R.M.S i) C V)) ∧
      Prefix R G i U E A B ∧ R.M.atIndex E (R.M.S i) = b ∧ G.col B i = G.col A i ∧
      Log f s (R.M.S i) E B ∧ G.edge F (G.col A i) (mother G s b (data G (R.M.S i) E B)) := by
  obtain ⟨C,V,pre,h,w⟩ := original chart mem e lt
  refine ⟨C,V,?_⟩
  obtain ⟨_,reg,⟨_,m₀,D,X,_,_,rfl,he,p,_,_,sent⟩,old⟩ := (chartAt chart h).mp w
  obtain ⟨rfl,_,de⟩ := motherInj he
  obtain ⟨eq,rfl,rfl⟩ := dataInj de
  have same : i = m₀ := R.succ_injective (by rw [R.s]; exact eq)
  subst m₀
  have seen (u) (r : u ≤ i) := (p.1 u r).trans (pre.1 u (r.trans (R.M.lt_next i).le))
  have fromLog := unpack f ((table_iff f _).mpr (chartRegistered chart mem e))
  have shifted : Issued f s (R.M.atIndex D i) b (data G i D X) (G.col A i) := by
    rcases sent with free|⟨α,v,q,tok,r,j,x,k,H,g,a,src,inside⟩
    · exact .inl free
    rw [pre.1 _ le_rfl] at inside
    exact .inr ⟨_,v,q,tok,r,j,x,k,H,g,a,src,(preserve R facts _ _ _ _ res).2.2
      ((fromLog.record facts).range facts ((R.M.next _ _).mpr lt) inside)⟩
  rw [←seen _ le_rfl] at step
  obtain ⟨E,B,log,last',pref,tag',write⟩ := addChild facts chart h (unpack f reg) step shifted
    (old.imp_left fun o => ⟨(dataInj (motherInj o.1.choose_spec.choose_spec.choose_spec.choose_spec).2.2).1,o.2⟩)
  exact ⟨E,B,pre,h,w,⟨fun u r => (pref.1 u r).symm.trans (seen u r),
    fun u r => (pref.2 u r).symm.trans ((p.2 u r).trans (pre.2 u (r.trans (R.M.lt_next i))))⟩,
    last',tag',log,write⟩
end
end R5TRNeighbors
