import R5TRHigherTicks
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

/-- A static record is never replaced when the cursor changes. The first event is R₁. -/
structure Run (G : Ground M) where
  axis : Axis M
  init : M.R
  top : M.R
  selected : M.F
  labels : M.R → M.F
  full : M.R → Pools G
  fibres : Pools G
  cut : M.R → M.R → M.N
  word : M.R → M.N → M.R
  boundary : M.R → M.R
  right : M.R → M.R
  colour : M.R → M.N → M.R
  key : M.R → M.N → M.R

namespace Run
variable (C : Run G) (B : Table G)

def X (s x : M.R) := B.X (last G) x ∧
    ∀ t, C.axis.has t → C.axis.lt t s → G.edge C.selected t x

def Prev (t s : M.R) := C.axis.has t ∧ C.axis.lt t s ∧
    ∀ r, C.axis.has r → C.axis.lt r s → r = t ∨ C.axis.lt r t

variable [LinearOrder M.N] [Zero M.N]
/-- Only prefixes actually reached on the shrinking domain require right events.
A recorded prefix is present at exactly those cuts on/after its own right event. -/
structure Stamp (B : Table G) (s x : M.R) (j : M.N) : Prop where
  marker : IsRight G C.axis (C.right (C.word x j))
  named : C.boundary (C.right (C.word x j)) = C.word x j
  covered : C.right (C.word x j) = s ∨ C.axis.lt (C.right (C.word x j)) s
  test : ∀ t, C.axis.has t → C.X B t x →
    (j < C.cut t x ↔ C.right (C.word x j) = t ∨ C.axis.lt (C.right (C.word x j)) t)

omit [Zero M.N] in
theorem Stamp.here {C : Run G} {B : Table G} {s x : M.R} {j : M.N} (a : C.Stamp B s x j) :
    C.axis.has (C.right (C.word x j)) := a.marker.adj.choose_spec.2.1

omit [Zero M.N] in
theorem Stamp.left {C : Run G} {B : Table G} {s x : M.R} {j : M.N} (a : C.Stamp B s x j) :
    ∃ t, C.Prev t (C.right (C.word x j)) := by
  obtain ⟨t,b,_,g,d⟩ := a.marker.adj
  exact ⟨t,b,g,d⟩

variable (R : RawModel M.pred)
structure Clock (n : ℕ) : Prop where
  paid : Paid C.axis
  beginAt : C.axis.has C.init
  first : ∀ s, C.axis.has s → C.init = s ∨ C.axis.lt C.init s
  endAt : C.axis.has C.top
  lastAt : ∀ s, C.axis.has s → s = C.top ∨ C.axis.lt s C.top
  start : ∀ x, C.cut C.init x = limit R (B.columns x)
  stop : ∀ x, C.X B C.top x → C.cut C.top x = R5TRTerminal.pos R (B.columns x) (grade G n)
  passed : ∀ s x, C.axis.has s → C.X B s x → ∀ j,
    j < C.cut s x ↔ j < limit R (B.columns x) ∨
      (limit R (B.columns x) ≤ j ∧ C.Stamp B s x j)
  different : ∀ s x, C.axis.has s → C.X B s x → ∀ i j,
    limit R (B.columns x) ≤ i → i < j → j < C.cut s x → C.word x i ≠ C.word x j

variable {C B R} {n : ℕ} {s t x y : M.R}

theorem lower (h : C.Clock B R n) (hs : C.axis.has s) (dx : C.X B s x) :
    limit R (B.columns x) ≤ C.cut s x := by
  by_contra! a
  exact (lt_irrefl _ ((h.passed _ _ hs dx _).mpr (.inl a)))

theorem monotone (h : C.Clock B R n) (hs : C.axis.has s) (ht : C.axis.has t)
    (l : C.axis.lt t s) (dx : C.X B s x) (dt : C.X B t x) : C.cut t x ≤ C.cut s x := by
  by_contra! a
  rcases (h.passed _ _ ht dt _).mp a with b|⟨_,r⟩
  · exact (not_lt.mpr (lower h hs dx) b)
  apply lt_irrefl (C.cut s x)
  apply (r.test s hs dx).mpr
  right
  rcases r.covered with eq|lt
  · rwa [eq]
  exact h.paid.order.trans _ _ _ r.here ht hs lt l

theorem hit (h : C.Clock B R n) (hs : C.axis.has s) (p : C.Prev t s)
    (dx : C.X B s x) (dt : C.X B t x) {j : M.N} (l : C.cut t x ≤ j) (r : j < C.cut s x) :
    C.right (C.word x j) = s ∧ C.word x j = C.boundary s := by
  have low := (lower h p.1 dt).trans l
  have a := ((h.passed _ _ hs dx _).mp r).resolve_left (not_lt.mpr low) |>.2
  have z := a.covered.resolve_right fun b => (not_lt.mpr l)
    ((a.test t p.1 dt).mpr (p.2.2 _ a.here b))
  exact ⟨z,by rw [←z,a.named]⟩

theorem advance (h : C.Clock B R n) (hs : C.axis.has s) (p : C.Prev t s)
    (dx : C.X B s x) (dt : C.X B t x) : C.cut s x = C.cut t x ∨
    C.cut s x = R.S (C.cut t x) ∧ C.word x (C.cut t x) = C.boundary s := by
  rcases (monotone h hs p.1 p.2.1 dx dt).eq_or_lt with e|l
  · exact .inl e.symm
  have a := (hit h hs p dx dt le_rfl l).2
  refine .inr ⟨?_,a⟩
  rw [R.s]
  apply le_antisymm _ ((R.M.next _ _).mpr l)
  by_contra! e
  exact h.different _ _ hs dx _ _ (lower h p.1 dt) (R.M.lt_next _) e
    (a.trans (hit h hs p dx dt (R.M.lt_next _).le e).2.symm)

/-- At a cut with no immediate predecessor, if any slot after R₁ has
been consumed, the final one was consumed at a genuine earlier right cut. -/
theorem earlier (h : C.Clock B R n) (hs : C.axis.has s) (dx : C.X B s x)
    (past : ∀ k, C.axis.has k → C.axis.lt k s → C.X B k x)
    (lim : ¬∃ t, C.Prev t s) (ht : C.axis.has t) (l : C.axis.lt t s) :
    ∃ k, C.axis.has k ∧ C.axis.lt k s ∧ (t = k ∨ C.axis.lt t k) ∧ C.cut k x = C.cut s x := by
  have e := monotone h hs ht l dx (past _ ht l)
  rcases e.eq_or_lt with eq|lt
  · exact ⟨t,ht,l,.inl rfl,eq⟩
  have a : C.cut s x ≠ G.zero := by
    intro z
    have v : M.pred lessIndex (C.cut t x) (C.cut s x) := by rw [R.less]; exact lt
    exact G.ar.zero _ (z ▸ v)
  obtain ⟨j,q⟩ := (G.ar.pred _).resolve_left a
  have g := G.ar.lt_succ j
  rw [R.less,q] at g
  have z := (Words.beforeNext G (i:=C.cut t x) (n:=j) (by rw [R.less,Ground.succ,q]; exact lt))
  rw [R.less] at z
  have le : C.cut t x ≤ j := le_of_lt_or_eq z
  have b := ((h.passed _ _ hs dx j).mp g).resolve_left
    (not_lt.mpr ((lower h ht (past _ ht l)).trans le)) |>.2
  have prev := b.covered.resolve_left (fun eq => lim (by rw [←eq]; exact b.left))
  have x' := past _ b.here prev
  refine ⟨_,b.here,prev,?_,le_antisymm (monotone h hs b.here prev dx x') ?_⟩
  · exact .inr ((h.paid.order.tri _ _ ht b.here).resolve_right fun e' =>
      not_lt.mpr le ((b.test _ ht (past _ ht l)).mpr (e'.imp_left Eq.symm)))
  have u := (b.test _ b.here x').mpr (.inl rfl)
  apply le_of_not_gt
  have v := (G.ar.succ _ _).mpr (show M.pred lessIndex j (C.cut (C.right (C.word x j)) x) from by
    rw [R.less]; exact u)
  rw [R.less,q] at v
  exact v
end Run
end
end R5TRHigher
