import R5TRHigherTransfer
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace R5TRHigher
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres
noncomputable section
variable {M : Model} {G : Ground M}

variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} {f : Frame path R} {B : Table G} {C : Run G} {n : ℕ}
  {D : Frozen G} {A : Axis M} {s t x y b : M.R}
namespace Run
variable (h : Book f B C D A n)
include h

theorem past (dx : C.X B s x) (ht : C.axis.has t) (l : C.axis.lt t s) : C.X B t x :=
  (h.sheet _ ht).selected _ (dx.2 _ ht l)

/-- The tail is taken in the chosen lists, not in the preselection domains. -/
theorem pairs (facts : Facts M) : R5TRTerminal.actualPairs B.tie C.axis C.fibres := by
  rintro s hs i x y ⟨j,hj,l,t⟩
  by_cases adj : ∃ k, C.Prev k s
  · obtain ⟨k,p⟩ := adj
    obtain ⟨u,g,rfl,rfl⟩ := t _ p.1 (p.2.2 _ hj l) p.2.1
    have a := transfer h facts hs p g
    exact ⟨a.1 i,a.2 i⟩
  have both (k) (hk : C.axis.has k) (e : j = k ∨ C.axis.lt j k) (v : C.axis.lt k s) :
      G.edge C.selected k x ∧ G.edge C.selected k y := by
    obtain ⟨u,g,rfl,rfl⟩ := t _ hk e v
    exact ⟨(h.sheet _ hk).union _ g i,(h.sheet _ hk).union _ g _⟩
  have sel := both j hj (.inl rfl) l
  have d : C.X B s x ∧ C.X B s y := by
    have u := (h.sheet _ hj).selected _ sel.1
    have v := (h.sheet _ hj).selected _ sel.2
    have all (k) (hk : C.axis.has k) (e : C.axis.lt k s) :
        G.edge C.selected k x ∧ G.edge C.selected k y := by
      rcases h.paid.order.tri _ _ hk hj with lt|rfl|lt
      · exact ⟨u.2 _ hk lt,v.2 _ hk lt⟩
      · exact sel
      exact both k hk (.inr lt) e
    exact ⟨⟨u.1,fun k hk e => (all k hk e).1⟩,v.1,fun k hk e => (all k hk e).2⟩
  obtain ⟨k,hk,lk,jk,ex⟩ := earlier h.toClock hs d.1 (fun _ => past h d.1) adj hj l
  obtain ⟨r,hr,lr,kr,ey⟩ := earlier h.toClock hs d.2 (fun _ => past h d.2) adj hk lk
  have eq : C.cut r x = C.cut s x := by
    rcases kr with rfl|lt
    · exact ex
    exact le_antisymm (monotone h.toClock hs hr lr d.1 (past h d.1 hr lr))
      (ex ▸ monotone h.toClock hr hk lt (past h d.1 hr lr) (past h d.1 hk lk))
  have jr : j = r ∨ C.axis.lt j r := by
    rcases jk with rfl|a
    · exact kr
    rcases kr with rfl|b
    · exact .inr a
    exact .inr (h.paid.order.trans _ _ _ hj hk hr a b)
  obtain ⟨u,g,rfl,rfl⟩ := t _ hr jr lr
  have tag := (mem h hr (g.1.1 i)).2
  have cmp := g.1.2 i
  have a := h.sheet _ hs
  have v := h.sheet _ hr
  rw [eq] at tag
  rw [v.retained,v.cmp,eq,ey] at cmp
  rw [a.retained,a.full,a.cmp]
  exact ⟨⟨d.1,(a.tag _ _ d.1).mpr tag⟩,cmp⟩

theorem supported : Fusion.Support B.tie C.axis C.fibres :=
  fun _ hs _ u => (h.sheet _ hs).support _ (mem h hs u).1

theorem initX (x : M.R) : C.X B C.init x ↔ B.X (last G) x := by
  refine ⟨And.left,fun d => ⟨d,fun s hs l => ?_⟩⟩
  rcases h.first _ hs with eq|e
  · exact (h.paid.order.irrefl _ hs (eq ▸ l)).elim
  exact (h.paid.order.irrefl _ hs (h.paid.order.trans _ _ _ hs h.beginAt hs l e)).elim

theorem initEq : C.fibres.row C.init = B.fibres.row (last G) := by
  have a := h.sheet _ h.beginAt
  have b := h.base.final
  rw [a.retained,b.retained]
  apply axisEq
  · intro x
    rw [a.full,b.full,←initX h]
    exact and_congr_right fun d => by
      rw [a.tag _ _ d,b.tag _ _ d.1,h.start]; rfl
  intro x y
  rw [a.cmp,b.cmp,h.start,h.start]; rfl

def route (h : Book f B C D A n) (facts : Facts M) {E T : Axis M} (start : B.fibres.row (last G) = E)
    (stop : C.fibres.row C.top = T) (bad : Bad G E) : R5TRClock.Route G E T := by
  have initial (s) (hs : C.axis.has s) (z : ¬∃ k, C.axis.has k ∧ C.axis.lt k s) :
      C.fibres.row s = E := by
    rw [←(h.first _ hs).resolve_right (fun l => z ⟨_,h.beginAt,l⟩),initEq h,start]
  exact ⟨C.axis,B.tie,C.fibres,⟨h.paid,h.base.tie⟩,supported h,
    R5TRTerminal.pairs h.base.tie h.paid (supported h) (pairs h facts)
      (fun s hs z => by unfold Pools.bad; rwa [initial _ hs z]),initial,_,h.endAt,stop⟩
end Run
end
end R5TRHigher
