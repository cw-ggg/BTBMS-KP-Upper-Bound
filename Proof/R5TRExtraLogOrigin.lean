import R5TRExtraLogUpdate
import R5TRSibling
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace R5TRExtraLog
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5WCode Encodable Denumerable
open OmegaY.PTO.Gap.SetTree (Term pair_inj)
open R5TRRegistration (Prefix data free stamp Closed Step Sent step_iff motherInj dataInj
  idxLow closedLow stepLow prefixLow dataLow motherLow sentLow Root rootLow)
open R5TRLater.Proposal (Extra)
open R5TRAssembly.Request (allSlots)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R)

open R5TRRegistration (sharesLow)
variable {f} {N : Axis M} {F : M.F} {s i L U b : M.N} {A tag α : M.R}

/-- Recover the original write of the next link, including a free first link. -/
theorem original (paid : Paid N) (chart : Chart G N (Update f) F) (mem : N.has tag)
    (e : G.edge F tag (mother G s (R.M.atIndex U L) (data G L U A))) (lt : i < L) :
    ∃ C V, Prefix R G (R.M.S i) U C A V ∧ N.has (G.col A i) ∧
      G.edge F (G.col A i) (mother G s (R.M.atIndex U (R.M.S i)) (data G (R.M.S i) C V)) := by
  obtain ⟨T,d⟩ := unary_family G.low (sharesLow f F s (R.M.S i) U A)
  have start : M.upper tag T := (d _).mpr ⟨L,U,A,(R.M.next _ _).mpr lt,
    ⟨fun _ _ => rfl,fun _ _ => rfl⟩,e⟩
  obtain ⟨γ,hγ,z,minimal⟩ := paid.wf T ⟨tag,mem,start⟩
  obtain ⟨K,C,V,k,p,g⟩ := (d _).mp z
  obtain ⟨_,_,⟨_,j,E,B,_,_,rfl,he,pre,t,_,_⟩,old⟩ := (chartAt chart hγ).mp g
  obtain ⟨rfl,_,de⟩ := motherInj he
  obtain ⟨rfl,rfl,rfl⟩ := dataInj de
  have ij := R.M.lt_next_iff.mp ((R.M.next _ _).mp k)
  have je : i = j := by
    rcases ij.eq_or_lt with h|h
    · exact h
    rcases old with ⟨⟨_,_,_,_,b⟩,_⟩|⟨β,y,hβ,b⟩
    · have a := (dataInj (motherInj b).2.2).1
      have zero : G.zero = (0 : M.N) := f.p.zero.trans R.z
      exact (not_lt.mpr (R.M.zero i) (a.trans zero ▸ h)).elim
    have m := (R.M.next _ _).mpr h
    exact (minimal β hβ b ((d β).mpr ⟨j,E,B,m,⟨fun n q => (p.1 n q).trans
      (pre.1 n (q.trans m)).symm,fun n q => (p.2 n q).trans
      (pre.2 n (q.trans_le m)).symm⟩,y⟩)).elim
  subst j
  rw [p.2 i (R.M.lt_next i),t]
  exact ⟨C,V,⟨fun n u => (p.1 n u).symm, fun n u => (p.2 n u).symm⟩,hγ,by rw [p.1 _ le_rfl]; exact g⟩

/-- The actual parent of the recovered write is an exact prefix, including all
previous labels. Its own write may be absent only for a free initial edge. -/
theorem sourceAt (paid : Paid N) (chart : Chart G N (Update f) F) (mem : N.has tag)
    (e : G.edge F tag (mother G s (R.M.atIndex U L) (data G L U A))) (lt : i < L) :
    ∃ C V D X, Prefix R G (R.M.S i) U C A V ∧ N.has (G.col A i) ∧
      G.edge F (G.col A i) (mother G s (R.M.atIndex U (R.M.S i)) (data G (R.M.S i) C V)) ∧
      Prefix R G i U D A X ∧ Log f s i D X ∧
      Issued f s (R.M.atIndex U i) (R.M.atIndex U (R.M.S i)) (data G i D X) (G.col A i) ∧
      ((i = G.zero ∧ ∃ tok, G.col A i = free G tok) ∨
        ∃ β, G.edge F β (mother G s (R.M.atIndex U i) (data G i D X)) ∧ N.has β ∧ N.lt β (G.col A i)) := by
  obtain ⟨C,V,pre,h,w⟩ := original paid chart mem e lt
  obtain ⟨_,reg,⟨_,j,D,X,_,_,rfl,he,p,_,_,sent⟩,old⟩ := (chartAt chart h).mp w
  obtain ⟨rfl,_,de⟩ := motherInj he
  obtain ⟨eq,rfl,rfl⟩ := dataInj de
  have same : i = j := R.succ_injective (by rw [R.s]; exact eq)
  subst j
  have pref : Prefix R G i U D A X :=
    ⟨fun u r => (p.1 u r).trans (pre.1 u (r.trans (R.M.lt_next i).le)),
     fun u r => (p.2 u r).trans (pre.2 u (r.trans (R.M.lt_next i)))⟩
  refine ⟨C,V,D,X,pre,h,w,pref,unpack f reg,?_⟩
  rw [←pref.1 _ le_rfl,←pre.1 _ le_rfl]
  exact ⟨sent,old.imp_left fun o => ⟨(dataInj (motherInj
    o.1.choose_spec.choose_spec.choose_spec.choose_spec).2.2).1,o.2⟩⟩

theorem chartOrigin (paid : Paid N) (c : Chart G N (Update f) F) (u : N.has tag)
    (v : G.edge F tag (mother G s (R.M.atIndex U L) (data G L U A)))
    (lt : i < L) (eq : G.col A i = stamp G α) :
    ∃ E B C V β, Prefix R G i U E A B ∧ N.has β ∧ N.lt β (stamp G α) ∧
      G.edge F β (mother G s (R.M.atIndex U i) (data G i E B)) ∧
      N.has (stamp G α) ∧ G.edge F (stamp G α)
        (mother G s (R.M.atIndex U (R.M.S i)) (data G (R.M.S i) C V)) ∧
      Dispatch f s (R.M.atIndex U i) (R.M.atIndex U (R.M.S i)) (data G i E B) α := by
  obtain ⟨C,V,E,B,_,h,w,p,_,z,o⟩ := sourceAt paid c u v lt
  rw [eq] at h w z o
  rcases o with ⟨_,_,a⟩|⟨β,y,hβ,l⟩
  · exact (G.ar.succ_ne _ (G.numeral_inj (G.pair_eq a).1)).elim
  exact ⟨E,B,C,V,β,p,hβ,l,y,h,w,dispatchOfStamp f z⟩

/-- Keep the original range request and log up to its issuer. The new last
edge is a genuine step from that issuer to the deeper root. -/
theorem reissue (facts : Facts M) (paid : Paid N) (chart : Chart G N (Update f) F)
    (mem : N.has tag)
    (e : G.edge F tag (mother G s (R.M.atIndex U L) (data G L U A)))
    (lt : i < L) (step : Step f s (R.M.atIndex U i) b)
    (res : program pr_resolve R (R.pair b (program pr_number R (R.M.atIndex U L))) =
      R.S (R.M.atIndex U L)) :
    ∃ C V E B, Prefix R G (R.M.S i) U C A V ∧ N.has (G.col A i) ∧
      G.edge F (G.col A i) (mother G s (R.M.atIndex U (R.M.S i)) (data G (R.M.S i) C V)) ∧
      Prefix R G i U E A B ∧ R.M.atIndex E (R.M.S i) = b ∧ G.col B i = G.col A i ∧
      Log f s (R.M.S i) E B ∧ G.edge F (G.col A i) (mother G s b (data G (R.M.S i) E B)) := by
  obtain ⟨C,V,D,X,pre,h,w,seen,log,sent,old⟩ := sourceAt paid chart mem e lt
  have shifted : Issued f s (R.M.atIndex U i) b (data G i D X) (G.col A i) := by
    rcases sent with free|⟨α,v,ordinary|unrestricted⟩
    · exact .inl free
    · obtain ⟨q,tok,r,j,x,k,H,g,a,src,inside⟩ := ordinary
      have fromLog := unpack f ((table_iff f _).mpr (chartRegistered chart mem e))
      exact .inr ⟨_,v,.inl ⟨q,tok,r,j,x,k,H,g,a,src,(preserve R facts _ _ _ _ res).2.2
        ((fromLog.record facts).range facts ((R.M.next _ _).mpr lt) inside)⟩⟩
    exact .inr ⟨α,v,.inr unrestricted⟩
  rw [←seen.1 _ le_rfl] at step shifted old
  obtain ⟨E,B,new,last',pref,tag',write⟩ := addChild facts chart h log step shifted old
  exact ⟨C,V,E,B,pre,h,w,⟨fun u r => (pref.1 u r).symm.trans (seen.1 u r),
    fun u r => (pref.2 u r).symm.trans (seen.2 u r)⟩,last',tag',new,write⟩

theorem locate (facts : Facts M) {j k H : M.N} (l : Log f s L U A)
    (v : f.At s (R.M.atIndex U L) (R.S j) k H) :
    ∃ i, i < L ∧ k = R.S (program pr_number R (R.M.atIndex U i)) ∧
      program pr_resolve R (R.pair (R.M.atIndex U L) (program pr_number R (R.M.atIndex U i))) =
        R.S (R.M.atIndex U i) := R5TRSibling.locateChain facts l.chain v

end
end R5TRExtraLog
