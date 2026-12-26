import R5TRExtraStartBase
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
namespace R5TRExtraColors
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks
open R5TRSibling (AtName dictionary)
open R5TRExtraOrder (Back)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {W : Window G} {F B S : M.F} {q tok x d p : M.R} {s a b j k H J l i : M.N}
  {n : ℕ} {T : Rows G}
open R5TRAssembly.Request (allSlots motherAt)
open GapStudy.ThreeSort.Arithmetic
open R5TRExtraStart (Gate)
open R5TRNest (sees)

/-- 实母链的严格前缀，未用槽高包含。 -/
def Ancestor (f : Frame path R) (x y : M.R) := ∃ s n D A i E B,
    G.col x G.zero = mother G s (R.M.atIndex D n) (data G n D A) ∧
    R5TRExtraLog.Log f s n D A ∧ i < n ∧ Prefix R G i D E A B ∧
    G.col y G.zero = mother G s (R.M.atIndex D i) (data G i E B)

/-- 所有真实前缀的原地址解析，包含同层边。 -/
theorem seesEarlier (facts : Facts M) {L D : M.N} (l : R5TRSibling.Chain f s L D)
    (hi : i < L) : sees R (R.M.atIndex D L) (R.M.atIndex D i) := by
  let a := R.M.atIndex D i
  let P (k : M.N) := i < k → k ≤ L → sees R (R.M.atIndex D k) a
  have ad : Geo.Ad R.M P := by
    have t := (internal R (program_pr pr_resolve)).comp
      (((R.M.K D).idx R.M.idFn).pair (R.M.K (program pr_number R a)))
    apply ((R.M.K i).lt R.M.idFn).imp
    apply (R.M.idFn.le (R.M.K L)).imp
    apply (t.eq (R.M.K (R.S a))).of_eq
    intro k
    rw [←R.p]; rfl
  refine R.M.ind ad (fun h => (not_lt.mpr (R.M.zero i) h).elim) ?_ L hi le_rfl
  intro k ih u v
  have lt := (R.M.next _ _).mp v
  obtain ⟨_,_,_,_,e⟩ := l.2 k lt
  rcases R.M.cleave u with t|t
  · have g := (l.record facts).increasing facts _ _ t lt.le
    exact (collapse R facts _ _ _ _ e g).symm.trans (ih t lt.le)
  subst k; exact e

/-- 任意签名的母号、真祖先、回母步。缺少高度包含时确为全槽请求。 -/
theorem originAt (facts : Facts M) (c : Gate f (axis W) F)
    (d : M.upper x (domain W F f)) {j : M.N}
    (a : R5TRExtraStart.Core.R5TRBooks.Tag f x j (stamp G (G.pair q tok))) :
    ∃ r s u v k e g,
      G.col x G.zero = mother G s v e ∧ Register.mom G q r = mother G s u g ∧
      Written G (axis W) F (mother G s u g) ∧
      (InHeight R (R.pair u k) v ∨ ∃ w, q = allSlots G w) ∧ f.Points s v j u ∧
      ∀ y, G.col y G.zero = Register.mom G q r → Ancestor f x y := by
  obtain ⟨st,β,hβ,edge⟩ := (domainAt W F f x).mp d
  obtain ⟨p,J,ent,s,n,D,A,i,ex,l,li,rfl,stampEq⟩ := a.resolve_left
    (fun h => notAbsent W (stamped W _) h.2)
  rw [ex] at edge
  obtain ⟨_,_,chart,_,gate⟩ := c
  obtain ⟨wr,ok⟩ := (gate _ hβ _ _ _ _ _).mp edge
  obtain ⟨E,B,_,_,γ,pre,hγ,_,write,_,_,dispatch⟩ :=
    R5TRExtraLog.chartOrigin (axisPaid W) chart hβ wr li stampEq
  have past := (gate _ hγ _ _ _ _ _).mpr ⟨write,by rw [pre.1 0 (R.M.zero _)]; exact ok⟩
  obtain ⟨tm,_,_,aliasEq,src⟩ := source f st
  have mx := (congrArg (fun y => G.col y G.zero) aliasEq).trans (aliasMother G _ _ _ _)
  obtain ⟨rfl,rfl,rfl⟩ := motherInj (mx.symm.trans ex)
  have pt : f.Points tm (R.M.atIndex D n) j (R.M.atIndex D i) :=
    ⟨_,J,(slot_of_column R facts src j).trans ent,seesEarlier facts l.chain li⟩
  suffices ∃ r k, Register.mom G q r = mother G tm (R.M.atIndex D i) (data G i E B) ∧
      (InHeight R (R.pair (R.M.atIndex D i) k) (R.M.atIndex D n) ∨ ∃ w, q = allSlots G w) by
    obtain ⟨r,k,eq,whereAt⟩ := this
    exact ⟨r,tm,_,_,k,_,_,ex,eq,⟨γ,hγ,past⟩,whereAt,pt,
      fun y u => ⟨_,_,_,_,_,_,_,ex,l,li,pre,u.trans eq⟩⟩
  rcases dispatch with ⟨_,_,r,k,z,_,_,e,slot,_,inside⟩|⟨w,_,r,e,eq⟩
  · obtain ⟨rfl,rfl⟩ := G.pair_eq e
    refine ⟨r,k,?_,.inl ((l.record facts).range facts ((R.M.next _ _).mpr li) inside)⟩
    rw [Register.mom,slot,name,(Rows.fields _ _ _).2]
  obtain ⟨rfl,rfl⟩ := G.pair_eq e
  refine ⟨G.pack r G.zero,G.zero,?_,.inr ⟨w,rfl⟩⟩
  rw [Register.mom,motherAt,Ground.pack,G.ar.raw.left_pair,eq]
end
end R5TRExtraColors
