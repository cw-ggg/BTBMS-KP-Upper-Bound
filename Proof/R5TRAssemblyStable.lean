import R5TRAssemblyInitial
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
namespace Page
variable (a : Start f facts)

theorem nakedStable : (naked a).Stable := by
  intro s hs no j hj l x y _ _
  have d := (naked a).paid
  rcases R5TRPropagate.view G hs with rfl|⟨n,b,rfl⟩
  · rcases R5TRPropagate.view G hj with rfl|⟨k,b,rfl⟩
    · exact (d.order.irrefl _ hj l).elim
    let u := max (G.succ k) (max (limit R (col f x)) (limit R (col f y)))
    have t : M.pred lessIndex k u := by
      have w := G.ar.lt_succ k
      rw [R.less] at w ⊢; exact w.trans_le (le_max_left _ _)
    refine ⟨_,here G u false,.inr (seqLt G (.inl t)),prior G _ _,?_⟩
    have v : max (limit R (col f x)) (limit R (col f y)) ≤ R.S u :=
      (le_max_right _ _).trans (by rw [R.s]; exact (R.M.lt_next _).le)
    change pos f _ _ = pos f _ _ ∧ pos f _ _ = pos f _ _
    rw [finitePos,finitePos,lastPos,lastPos]
    exact ⟨min_eq_right ((le_max_left _ _).trans v),min_eq_right ((le_max_right _ _).trans v)⟩
  apply False.elim
  apply no
  cases b
  · rcases G.ar.pred n with rfl|⟨k,rfl⟩
    · rcases R5TRPropagate.view G hj with rfl|⟨i,b,rfl⟩
      · exact (notLast G d hs l).elim
      exact (G.ar.zero _ ((increasing G d l).resolve_right (by simp))).elim
    refine ⟨_,here G k true,seqLt G (.inl (G.ar.lt_succ _)),?_⟩
    intro z hz e
    rcases R5TRPropagate.view G hz with rfl|⟨i,b,rfl⟩
    · exact (notLast G d hs e).elim
    rcases Words.beforeNext G ((increasing G d e).resolve_right (by simp)) with lt|rfl
    · exact .inr (seqLt G (.inl lt))
    cases b
    · exact .inr (seqLt G (.inr ⟨rfl,rfl,rfl⟩))
    exact .inl rfl
  refine ⟨_,here G n false,seqLt G (.inr ⟨rfl,rfl,rfl⟩),?_⟩
  intro z hz e
  rcases R5TRPropagate.view G hz with rfl|⟨i,b,rfl⟩
  · exact (notLast G d hs e).elim
  rcases increasing G d e with lt|⟨rfl,rfl,_⟩
  · exact .inr (seqLt G (.inl lt))
  exact .inl rfl
end Page

namespace Span
variable {a : Start f facts} {r : Span a} {c : Codes G} {α : M.R}

theorem stable (h : r.Prefixes c α n) : r.p.Stable := by
  intro s hs adj j hj l x y dx dy
  have k := r.clock c α h
  have past {x : M.R} (v : r.p.XAt s x) (t) (ht : r.p.axis.has t) (e : r.p.axis.lt t s) :=
    (r.dom c α t x).mpr (r.sound.prev _ ht _ (v.2 _ ht e)).1
  have a := (r.dom c α _ _).mpr dx
  obtain ⟨i,hi,u,ji,ex⟩ := Run.earlier k hs a (past dx) adj hj l
  obtain ⟨t,ht,v,it,ey⟩ := Run.earlier k hs ((r.dom c α _ _).mpr dy) (past dy) adj hi u
  refine ⟨t,ht,?_,v,?_,ey⟩
  · rcases ji with rfl|b
    · exact it
    rcases it with rfl|e
    · exact .inr b
    exact .inr (r.p.paid.order.trans _ _ _ hj hi ht b e)
  rcases it with rfl|e
  · exact ex
  exact le_antisymm (Run.monotone k hs ht v a (past dx t ht v))
    (ex.ge.trans (Run.monotone k ht hi e (past dx t ht v) (past dx i hi u)))

theorem allTags (h : r.Prefixes c α n) : r.p.Total a := fun _ hs _ v =>
  r.total v (Run.lower (r.clock c α h) hs ((r.dom c α _ _).mpr v))

theorem joinedStart (r : Span a) (b : M.R) : r.p.row a r.init b = (Page.naked a).row a (last G) b := by
  rw [Page.nakedRow]
  apply axisEq
  · intro x
    have d : r.p.XAt r.init x ↔ BeforeCut a.W a.F f a.H (last G) x := by
      rw [Page.XAt,r.entry]
      refine ⟨And.left,fun h => ⟨h,?_⟩⟩
      intro s hs l
      rcases r.first _ hs with e|t
      · rw [e] at l; exact (r.p.paid.order.irrefl _ hs l).elim
      exact (r.p.paid.order.irrefl _ hs (r.p.paid.order.trans _ _ _ hs r.here hs l t)).elim
    simp only [Page.row,Row,d,r.cursor,lastPos]
  intro x y
  simp only [Page.row,Row,Page.cmp,Less,r.cursor,lastPos]
end Span
end
end R5TRAssembly
