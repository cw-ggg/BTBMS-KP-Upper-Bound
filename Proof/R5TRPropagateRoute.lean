import R5TRPropagateTransfer
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5TRPropagate.Table
open OneY.PairPTO.ACA GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5TRClock R5TRTrack R5TRAlignment R5UpperSeeds
noncomputable section
variable {M : Model} {G : Ground M} [LinearOrder M.N] [Zero M.N]
    {R : RawModel M.pred} {m : ℕ} {path : R5TRClock.Path m G} {f : Frame path R}
    {T : Table G} {s t x y : M.R} {n : M.N}
open Fusion

include R in
private theorem chooseLater {j : M.N} {r : Bool} (b : M.N) :
    ∃ k, b ≤ k ∧ (old G).lt (event G j r) (event G k false) := by
  let k := max b (G.succ j)
  have l : j < G.succ j := by have h := G.ar.lt_succ j; rw [R.less] at h; exact h
  exact ⟨k,le_max_left _ _,seqLt G (.inl (by rw [R.less]; exact l.trans_le (le_max_right _ _)))⟩

/-- The cut on both fixed rows is computed at a single genuine right
event. The full limit carrier is checked against *every* earlier cut. -/
theorem atLast (d : Paid (old G)) (h : Book f T)
    (ready : Prior T.tie (old G) T.fibres (last G))
    {i : M.N} (tail : Tail T.tie (old G) T.fibres (last G) i x y) :
    (T.fibres.row (last G)).has x ∧ (T.fibres.row (last G)).lt y x := by
  obtain ⟨j,hj,l,t⟩ := tail
  rcases R5TRPropagate.view G hj with rfl | ⟨a,b,rfl⟩
  · exact (d.order.irrefl _ hj l).elim
  let m' := max (limit R (T.columns x)) (limit R (T.columns y))
  obtain ⟨k,c,r⟩ := chooseLater (R:=R) (j:=a) (r:=b) (G:=G) m'
  obtain ⟨u,p⟩ := ready _ (here G k false) (prior G _ _)
  obtain ⟨rfl,rfl⟩ := t _ (here G k false) (.inr r) (prior G _ _) u p
  have m1 : T.X (last G) (G.col u i) := by
    have sel := (h.finite k false).union _ p i
    refine ⟨((h.finite _ _).selected _ sel).1,?_⟩
    intro z hz v
    rcases d.order.tri _ _ hz (here G k false) with e|rfl|e
    · exact ((h.finite _ _).selected _ sel).2 _ hz e
    · exact sel
    obtain ⟨w,o⟩ := ready _ hz v
    have q := (t _ hz (.inr (d.order.trans _ _ _ hj (here G k false) hz r e)) v w o).1
    rw [←q]
    rcases R5TRPropagate.view G hz with rfl | ⟨l',s',rfl⟩
    · exact (d.order.irrefl _ hz v).elim
    exact (h.finite l' s').union _ o i
  have le : m' ≤ R.S k := c.trans (by rw [R.s]; exact (R.M.lt_next _).le)
  exact unchanged (h.finite k false) h.final m1
    (min_eq_right ((le_max_left _ _).trans le)) (min_eq_right ((le_max_right _ _).trans le))
    (p.1.1 i) (p.1.2 i)

omit [LinearOrder M.N] [Zero M.N] in
theorem first (h : (old G).has s)
    (z : ¬∃ j, (old G).has j ∧ (old G).lt j s) : s = event G G.zero false := by
  rcases R5TRPropagate.view G h with rfl | ⟨i,b,rfl⟩
  · exact (z ⟨_,here G G.zero false,prior G _ _⟩).elim
  cases b
  · rcases G.ar.pred i with rfl|⟨a,rfl⟩
    · rfl
    exact (z ⟨_,here G a true,seqLt G (.inl (G.ar.lt_succ _))⟩).elim
  exact (z ⟨_,here G i false,seqLt G (.inr ⟨rfl,rfl,rfl⟩)⟩).elim

theorem supported (h : Book f T) : Support T.tie (old G) T.fibres := by
    intro j hj u e
    have get {s : M.R} {k} (r : T.Sheet R s k) (t : (T.fibres.row s).has u) : T.tie.has u := by
      rw [r.retained,r.full] at t; exact r.support _ t.1
    rcases R5TRPropagate.view G hj with rfl | ⟨a,b,rfl⟩
    · exact get h.final e
    exact get (h.finite _ _) e

theorem pairs (facts : Facts M) (d : Paid (old G)) (h : Book f T)
    (start : T.fibres.bad (event G G.zero false)) : Pairs T.tie (old G) T.fibres := by
  refine guarded h.tie d (supported h) (fun s hs z => by rw [first hs z]; exact start) ?_
  intro s hs ready i x y tail
  rcases R5TRPropagate.view G hs with rfl | ⟨a,b,rfl⟩
  · exact atLast d h ready tail
  obtain ⟨j,hj,l,c⟩ := tail
  rcases R5TRPropagate.view G hj with rfl | ⟨k,v,rfl⟩
  · exact (notLast G d hs l).elim
  cases b
  · have lt := (increasing G d l).resolve_right (by simp)
    rcases G.ar.pred a with rfl | ⟨a,rfl⟩
    · exact (G.ar.zero _ lt).elim
    have adj (n r) (e : (old G).lt (event G n r) (event G (G.succ a) false)) :
        event G n r = event G a true ∨ (old G).lt (event G n r) (event G a true) := by
      rcases Words.beforeNext G ((increasing G d e).resolve_right (by simp)) with t|rfl
      · exact .inr (seqLt G (.inl t))
      cases r
      · exact .inr (seqLt G (.inr ⟨rfl,rfl,rfl⟩))
      exact .inl rfl
    have e := seqLt G (a:=true) (b:=false) (.inl (G.ar.lt_succ a))
    obtain ⟨u,p⟩ := ready _ (here G a true) e
    obtain ⟨rfl,rfl⟩ := c _ (here G a true) (adj k v l) e u p
    have m' := pre d h hs adj p
    change ∀ i, T.X (event G (G.ar.raw.S a) false) (G.col u i) at m'
    rw [f.p.succ] at m' ⊢
    have w := transfer facts h p m'
    exact ⟨w.1 i,w.2 i⟩
  have adj (n r) (e : (old G).lt (event G n r) (event G a true)) :
      event G n r = event G a false ∨ (old G).lt (event G n r) (event G a false) := by
    rcases increasing G d e with t|⟨rfl,rfl,_⟩
    · exact .inr (seqLt G (.inl t))
    exact .inl rfl
  have e := seqLt G (i:=a) (.inr ⟨rfl,rfl,rfl⟩)
  obtain ⟨u,p⟩ := ready _ (here G a false) e
  obtain ⟨rfl,rfl⟩ := c _ (here G a false) (adj k v l) e u p
  exact unchanged (h.finite a false) (h.finite a true) (pre d h hs adj p i) rfl rfl
    (p.1.1 i) (p.1.2 i)

/-- A Route for the original endpoints, using the bottom witness only
once to handle the otherwise vacuous universal quantifier in Pairs. -/
def route (facts : Facts M) (w : R5AdmissibleDomain.HasW G) (h : Book f T)
    {B E : Axis M} (b : T.fibres.row (event G G.zero false) = B)
    (e : T.fibres.row (last G) = E) (bad : Bad G B) : R5TRClock.Route G B E where
  cuts := old G
  tie := T.tie
  fibres := T.fibres
  clocks := ⟨paid G w,h.tie⟩
  support := supported h
  pairs := pairs facts (paid G w) h (by unfold Pools.bad; rwa [b])
  first := fun _ a r => by rw [first a r]; exact b
  last := ⟨_,endHere G,e⟩

theorem carry (facts : Facts M) (w : R5AdmissibleDomain.HasW G) (h : Book f T)
    {B E : Axis M} (b : T.fibres.row (event G G.zero false) = B)
    (e : T.fibres.row (last G) = E) (bad : Bad G B) : Bad G E :=
  (route facts w h b e bad).carry bad

end
end R5TRPropagate.Table
