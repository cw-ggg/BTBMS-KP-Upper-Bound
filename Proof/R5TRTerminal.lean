import R5TRTerminalRows
import R5TRTerminalBody
import R5TRTerminalRequest

/-! The terminal table on the very same path and the same old cut axis. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TRTerminal
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open R5AdmissibleDomain Primitive R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment
open R5WCode Encodable Denumerable
open TBMS.Native (Entry Column)
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section

variable {M : Model} {G : Ground M}
namespace Initial
variable (D : Initial G)

theorem sliceLow (b : M.R) : Binary (M:=M) (fun s => (D.fullRow s b).has) :=
  fun u v => (G.edge_def (Term.const _) u v).and
    (((real u).pair G (real v)).edge G (Real.const _) (Term.const _))

def slice (b : M.R) : Pools G := ⟨(binary_family G (E:=fun s => (D.fullRow s b).has) (D.sliceLow b)).choose,D.X.relation⟩

theorem slice_eq (b s : M.R) : (D.slice b).row s = D.fullRow s b := by
  have e : ((D.slice b).row s).has = (D.fullRow s b).has :=
    funext fun x => propext ((binary_family G (E:=fun s => (D.fullRow s b).has) (D.sliceLow b)).choose_spec s x)
  exact congrArg (fun P => Axis.mk P (D.X.row s).lt) e

theorem defined (s b : M.R) : (D.fullRow s b).Defined :=
  ⟨fun h => D.sliceLow b (Term.const _) h,(D.X.input.defined D.names s).lt⟩
end Initial

variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} (f : Frame path R)

structure Tables (G : Ground M) where
  D : Initial G
  finish : M.R
  absent : M.R
  zero : M.R
  clock : Fair G D.signs
  blocks : M.F
  closedCmp : M.F
  firstCmp : M.F
  laterCmp : M.F
  frozen : M.F

namespace Tables
variable (T : Tables G)


def register : Register M where
  carrier := (unary_family G.low (P:=(T.D.X.row T.finish).has)
    (fun t => G.edge_def (Term.const _) (Term.const _) t)).choose
  frozen := T.frozen
  comparison := (binary_family G (E:=fun _ x => G.edge T.D.X.relation T.finish x)
    (fun _ t => G.edge_def (Term.const _) (Term.const _) t)).choose

/-- Only the final cut's names are recomputed. Missing response is a separate
sign. A genuine label must be read at an actual surviving parent address. -/
def finalMark (x b : M.R) := (b = T.absent ∧ ¬∃ c, Fibre f (lastGrade G m) T.register c x) ∨
  (b ≠ T.absent ∧ Fibre f (lastGrade G m) T.register b x)

theorem finalLow : Binary (M:=M) (T.finalMark f) := by
  intro _ _ _ _ x b
  have h := Simple.eqR b (Term.const T.absent)
  exact (h.and (Simple.neg (exR fun _ r _ t => fibreLow f _ _ t (r.real x)))).or
    (h.neg.and (fibreLow f _ _ b x))

def update (u b : M.R) := ∃ s x, G.pair s x = u ∧
  ((s=T.finish ∧ T.finalMark f x b) ∨ (s≠T.finish ∧ T.D.mark s x b))

theorem updateLow : Binary (M:=M) (T.update f) := by
  intro _ _ _ _ a b
  refine exR ?_
  intro _ _ _ r _ s
  refine exR ?_
  intro _ _ _ k _ x
  have p := r.trans k
  have eq := Simple.eqR (k.real s) (Term.const T.finish)
  exact (G.pair_def (k.real s) x (p.real a)).and ((eq.and (T.finalLow f x (p.real b))).or
    (eq.neg.and (((real (k.real s)).pair G (real x)).edge G (real (p.real b)) (Term.const _))))

def run : Initial G := { T.D with names := (binary_family G (T.updateLow f)).choose }

theorem mark (s x b : M.R) : (T.run f).mark s x b ↔
    (s=T.finish ∧ T.finalMark f x b) ∨ (s≠T.finish ∧ T.D.mark s x b) := by
  refine ((binary_family G (T.updateLow f)).choose_spec (G.pair s x) b).trans ?_
  constructor
  · rintro ⟨u,y,e,h⟩
    obtain ⟨rfl,rfl⟩ := G.pair_eq e
    exact h
  exact fun h => ⟨_,_,rfl,h⟩

theorem terminalMark (x b : M.R) : (T.run f).mark T.finish x b ↔ T.finalMark f x b := by
  simp only [T.mark f,Ne,not_true_eq_false,true_and,false_and,or_false]

theorem earlier {s : M.R} (e : s ≠ T.finish) (x b : M.R) :
    (T.run f).mark s x b ↔ T.D.mark s x b := by
  simp only [T.mark f,Ne,e,false_and,not_false_eq_true,true_and,false_or]

theorem absent_iff (facts : Facts M) (hm : 2 ≤ m) (x b : M.R) :
    (T.run f).mark T.finish x b ↔ b = T.absent := by
  have empty (c) : ¬ Fibre f (lastGrade G m) T.register c x :=
    fun h => noParent f facts hm _ _ _ ((member f _ _ _ _).mpr h)
  rw [T.terminalMark f]
  exact ⟨fun h => h.elim And.left (fun r => (empty _ r.2).elim),
    fun e => .inl ⟨e,by rintro ⟨c,h⟩; exact empty c h⟩⟩

theorem endpoint {b : M.R} (h : b ≠ T.absent) :
    (T.run f).fullRow T.finish b = (fibres f (lastGrade G m) T.register).row b := by
  have eq : ((T.run f).fullRow T.finish b).has = ((fibres f (lastGrade G m) T.register).row b).has := by
    funext x
    apply propext
    rw [member]
    change (T.D.X.row T.finish).has x ∧ (T.run f).mark T.finish x b ↔ _
    simp only [T.terminalMark f,finalMark,Ne,h,false_and,not_false_eq_true,true_and,false_or]
    refine ⟨And.right,fun v => ⟨?_,v⟩⟩
    obtain ⟨_,_,_,_,_,_,t,_⟩ := v
    exact ((unary_family G.low (P:=(T.D.X.row T.finish).has)
      (fun u => G.edge_def (Term.const _) (Term.const _) u)).choose_spec _).mp t
  have rel : ((T.run f).fullRow T.finish b).lt = ((fibres f (lastGrade G m) T.register).row b).lt := by
    funext x y
    exact propext (((binary_family G (E:=fun _ z => G.edge T.D.X.relation T.finish z)
      (fun _ u => G.edge_def (Term.const _) (Term.const _) u)).choose_spec b (G.pair x y)).symm)
  exact congrArg₂ Axis.mk eq rel

def mothers := (T.run f).fullRow T.finish T.absent

def first := pool f T.blocks (fixedSign G T.zero) T.firstCmp

def unrestricted := pool f T.blocks (T.clock.retained T.D.order) T.laterCmp

def rows : LastRows G where
  mothers := T.mothers f
  tie := T.D.tie
  bottom := T.unrestricted f
  target := fibres f (lastGrade G m) T.register
  retained := T.clock.retained T.D.order

structure Blocks where
  closedSupport : ∀ x, (closed f T.closedCmp).has x → T.D.tie.has x
  outer : Body G (forests f) (closed f T.closedCmp)
  inner : ∀ q, Chosen G T.D.tie (closed f T.closedCmp) q →
    Body G (selected G (closed f T.closedCmp) q) ((T.first f).row q)
  later : ∀ q, Chosen G T.D.tie (T.mothers f) q →
    Body G (selected G (T.mothers f) q) ((T.unrestricted f).row q)

structure History : Prop where
  priority : (T.run f).Priority
  preserve : (T.run f).Preserve
  finishIn : T.D.cuts.has T.finish
  zeroIn : T.D.signs.has T.zero
  initial : ∀ s, T.D.cuts.has s → (¬∃ j, T.D.cuts.has j ∧ T.D.cuts.lt j s) →
    ∀ q, Chosen G T.D.tie (closed f T.closedCmp) q → (T.run f).fullRow s T.zero = (T.first f).row q
  genuine : ∀ q b, G.edge T.clock.copies q b → b ≠ T.absent
  issued : ∀ q b, Chosen G T.D.tie (T.mothers f) q → T.clock.late q b →
    ∀ s, T.D.cuts.has s → (¬∃ j, T.D.cuts.has j ∧ T.D.cuts.lt j s) →
      (T.run f).fullRow s b = (T.unrestricted f).row q
  pairs : ∀ q b, Chosen G T.D.tie (T.mothers f) q → T.clock.late q b →
    actualPairs T.D.tie T.D.cuts ((T.run f).slice b)

theorem firstBad (w : HasW G) (r : T.Blocks f) (h : T.History f) {s : M.R}
    (a : T.D.cuts.has s) (z : ¬∃ j, T.D.cuts.has j ∧ T.D.cuts.lt j s) :
    Bad G ((T.run f).fullRow s T.zero) := by
  apply startBad f w ((T.run f).defined _ _)
  refine ⟨_,closedLow f T.closedCmp,_,T.D.fixed,r.closedSupport,r.outer,?_⟩
  intro q p
  rw [h.initial s a z q p]
  exact r.inner q p

theorem survivesInitial (w : HasW G) (facts : Facts M) (hm : 2 ≤ m)
    (r : T.Blocks f) (h : T.History f) : Bad G (T.mothers f) := by
  obtain ⟨b,q,l⟩ := (T.run f).leastAt w h.priority h.preserve
    (fun _ a z => ⟨_,h.zeroIn,T.firstBad f w r h a z⟩) h.finishIn
  by_cases e : b = T.absent
  · subst b; exact ⟨q,l.2.1.1⟩
  have hit := l.2.1.1.1 G.zero
  rw [T.endpoint f e] at hit
  exact (noParent f facts hm _ _ _ hit).elim

theorem bottomBad (w : HasW G) (r : T.Blocks f) {q}
    (t : Chosen G T.D.tie (T.mothers f) q) : (T.unrestricted f).bad q :=
  readback w ((T.run f).defined _ _) ((T.unrestricted f).input.defined T.blocks q) t.1 (r.later _ t)

def route (w : HasW G) (r : T.Blocks f) (h : T.History f) {q b} (t : Chosen G T.D.tie (T.mothers f) q)
    (u : T.clock.late q b) : R5TRClock.Route G ((T.unrestricted f).row q)
      ((fibres f (lastGrade G m) T.register).row b) where
  cuts := T.D.cuts
  tie := T.D.tie
  fibres := (T.run f).slice b
  clocks := ⟨T.D.clock,T.D.fixed⟩
  support := by
    intro s a x v
    rw [Initial.slice_eq] at v
    exact T.D.support _ a _ v.1
  pairs := by
    refine pairs T.D.fixed T.D.clock ?_ (h.pairs _ _ t u) ?_
    · intro s a x v
      rw [Initial.slice_eq] at v
      exact T.D.support _ a _ v.1
    intro s a z
    unfold Pools.bad
    rw [Initial.slice_eq,h.issued _ _ t u s a z]
    exact T.bottomBad f w r t
  first := fun s a z => ((T.run f).slice_eq _ _).trans (h.issued _ _ t u s a z)
  last := ⟨_,h.finishIn,((T.run f).slice_eq _ _).trans (T.endpoint f (h.genuine _ _ u.1.2.1))⟩

theorem laws (w : HasW G) (facts : Facts M) (hm : 2 ≤ m)
    (r : T.Blocks f) (h : T.History f) : LastLaws (readings path) m (T.rows f) where
  tie := T.D.fixed
  support := fun _ x => T.D.support _ h.finishIn _ x.1
  lower := (T.run f).defined _ _
  survives := T.survivesInitial f w facts hm r h
  readback := fun _ t => T.bottomBad f w r t
  late := fun q _ => (T.clock.issue T.D.order q).exists
  route := fun q b t u => ⟨T.route f w r h t ((T.clock.issued T.D.order q b).mp u)⟩
  remaining := by
    intro _ _ _ _ _ t
    obtain ⟨_,v⟩ := survives f facts t
    exact f.remaining facts v

end Tables

/-- Only stages reached along this plan need the finite block
comparisons and the two-term propagation tests. -/
structure Build where
  plan : Plan G
  base : Stage G
  names : Paid plan.names
  initial : Paid base.colors
  step : ∀ n, n < m-1 → ∀ s, plan.Done base n s → Paid s.colors →
    (plan.rows n s).FiniteRows ∧ Nonempty (f.Physical n (plan.rows n s)) ∧
      Lower (M:=M) (plan.rule n s)
  finish : ∀ s, plan.Done base (m-1) s → Paid s.colors →
    ∃ T : Tables G, T.D.signs = plan.names ∧ Nonempty (T.Blocks f) ∧ T.History f

/-- Fill the original structure. Unreachable entries of its total `last`
function are unused. -/
def construction (w : HasW G) (facts : Facts M) (hm : 2 ≤ m) (a : Build f) :
    f.Construction := by
  classical
  let live (s : Stage G) := a.plan.Done a.base (m-1) s ∧ Paid s.colors
  let get (s : Stage G) (h : live s) := a.finish s h.1 h.2
  let unused : Pools G := ⟨f.residual,f.residual⟩
  let last (s : Stage G) := if h : live s then (get s h).choose.rows f
    else (⟨s.colors,s.colors,unused,unused,f.residual⟩ : LastRows G)
  refine ⟨a.plan,a.base,last,a.names,a.initial,a.step,?_⟩
  intro s d b
  have l : live s := ⟨d,b⟩
  unfold last
  rw [dif_pos l]
  obtain ⟨_,⟨r⟩,h⟩ := (get s l).choose_spec
  exact Tables.laws f _ w facts hm r h

theorem perSeed (build : ∀ m, 2 ≤ m → ∀ (M : Model) (G : Ground M),
    RealClock.Scheme G → HasW G → Facts M → ∀ path : R5TRClock.Path m G,
    ∀ [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R),
      Nonempty (Build f)) : PerSeed := by
  apply R5TRAlignment.perSeed
  intro n h N K sch w facts a inst z B g
  obtain ⟨r⟩ := build n h N K sch w facts a g
  exact ⟨construction g w facts h r⟩

end
end R5TRTerminal
