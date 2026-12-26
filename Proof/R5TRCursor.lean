import R5TRCursorTrace
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
namespace R5TRCursor
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRHigher R5TRBooks
open R5TRAssembly R5TRHigher.Join
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {X : Type} {Γ : Ctx M X}
variable {A B : Axis M}

theorem tagDef (G : Ground M) (a : A.Defined) (t : M.R) : (tagged G A t).Defined := by
  constructor
  · intro _ _ _ v
    exact exR fun _ r _ b => (a.has b).and (G.pair_def (Term.const _) b (r.real v))
  intro _ _ _ _ h b
  refine exR ?_
  intro _ _ _ r _ c
  refine exR ?_
  intro _ _ _ k _ d
  exact (a.lt (k.real c) d).and ((G.pair_def (Term.const t) (k.real c)
    ((r.trans k).real h)).and (G.pair_def (Term.const t) d ((r.trans k).real b)))

theorem sumDef (G : Ground M) (a : A.Defined) (b : B.Defined) : (sum G A B).Defined := by
  have l := tagDef G a (G.numeral G.zero)
  have r := tagDef G b (G.numeral G.one)
  exact ⟨fun x => (l.has x).or (r.has x),fun x y =>
    ((l.has x).and ((r.has y).or (l.lt x y))).or ((r.has x).and ((r.has y).and (r.lt x y)))⟩

theorem cutsDef (w : HasW G) (a : A.Defined) (b : B.Defined) : (cuts G A B).Defined := by
  obtain ⟨C,rfl,_⟩ := full w
  let G := C.toGround
  have q := Words.defined G _ (stop G) (sumDef G (pointPaid G).low (sumDef G a b))
  have d : Unary (M:=M) (involves G B) := by
    intro _ _ _ h
    refine exN ?_
    intro _ _ _ r _ i
    refine exR ?_
    intro _ _ _ k _ t
    exact (b.has t).and ((G.col_def (real ((r.trans k).real h)) (num (k.num i))).eq
      ((Real.const _).pair G ((Real.const _).pair G (real t))))
  have e : (R5TRClock.filter (words G (sum G A B)) (involves G B)).Defined :=
    ⟨fun x => (q.has x).and (d x),q.lt⟩
  have p := (pointPaid G).low
  exact sumDef G (Axis.defined_lex C e (sumDef G p p)) p
variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} {f : Frame path R} {facts : Facts M} {a : Start f facts}
variable {n : ℕ} {s : Stage G} {u : Program.State a s} {c : Codes G}

/-- The cursor branch is available before the new rows are paid. -/
theorem availableBefore (a : Start f facts) (n : ℕ) (old : s.colors.Defined) : Setup a n s :=
  ⟨sumDef G (pointPaid G).low (sumDef G old (a.rows n s).colorsLow),
   cutsDef a.w old (a.rows n s).colorsLow⟩

theorem actualCursor (u : Program.State a s) (n : ℕ) (t x : M.R) :
    ((program a).cursor n s).atCut t x = (availableBefore a n u.paid.low).read t x := by
  rw [programAt (availableBefore a n u.paid.low)]; rfl

theorem fromTrace (v : (program a).Trace n s u) :
    ∃ c, Made a n s u c ∧ ∀ α, u.r.Prefixes c α n := by
  obtain ⟨c,k⟩ := made v
  exact ⟨c,k,k.prefixes⟩

theorem advance (sch : RealClock.Scheme G) (v : Made a n s u c)
    (g : Prepared a.W a.F f facts n (a.mothersOf s) s.colors u.r.p.axis) :
    ∃ K, ∃ w : Program.State a (s.next (a.rows n s) K),
      (program a).Trace (n+1) _ w ∧ Made a (n+1) _ w (glue (availableBefore a n u.paid.low) c) ∧
      ∀ α, w.r.Prefixes (glue (availableBefore a n u.paid.low) c) α (n+1) := by
  have p : Paid (a.rows n s).colors := g.paid a.w a.writes
  have q : Paid ((program a).plan.clock n s) := schedulePaid _ _ _ a.w (namesPaid _) u.paid p
  have l : Lower (M:=M) ((program a).plan.rule n s) :=
    ((program a).slice n s (cutsPaid G _ _ a.w u.paid p)).lower a
  obtain ⟨K,h⟩ := q.recurse sch l
  have b := v.push K p h
  exact ⟨K,_,b.trace,b,b.prefixes⟩

theorem through (sch : RealClock.Scheme G) (h : (program a).Checks) (hn : n ≤ m-1) :
    ∃ s, (program a).plan.Done (base G) n s ∧ ∃ u c, Made a n s u c ∧
      ∀ α, u.r.Prefixes c α n := by
  obtain ⟨s,t,u,v⟩ := Program.through h sch hn
  exact ⟨s,t,u,fromTrace v⟩

/-- A consumed slot has an actual adjacent pair of cuts, even if the row
leaves the selection after the observed cut. No comparison hypothesis is used. -/
theorem Made.firstUse (v : Made a n s u c) {t x : M.R} {j : M.N}
    (m : u.r.p.axis.has t) (y : u.r.p.XAt t x) (lo : limit R (col f x) ≤ j)
    (hi : j < u.r.p.cursor.atCut t x) :
    let k := c.right (c.word x j)
    c.boundary k = c.word x j ∧ Seen u.r.p.axis k t ∧
    ∃ l, Adj u.r.p.axis l k ∧ u.r.p.XAt l x ∧ u.r.p.XAt k x ∧
      u.r.p.cursor.atCut l x = j ∧ u.r.p.cursor.atCut k x = R.S j := by
  have e := v.tracks.record _ _ m y _ lo hi
  let k := c.right (c.word x j)
  have seen : Seen u.r.p.axis k t := (e.test _ m y).mp hi
  obtain ⟨l,q⟩ := e.event.adj
  have b : u.r.p.XAt k x := by
    rcases seen with r|r
    · rwa [r]
    exact (u.r.sound.prev _ q.2.1 _ (y.2 _ q.2.1 r)).1
  have a' := (u.r.sound.prev _ q.1 _ (b.2 _ q.1 q.2.2.1)).1
  have le : u.r.p.cursor.atCut l x ≤ j := by
    by_contra! lt
    have s' := u.r.p.paid.order
    rcases (e.test _ q.1 a').mp lt with z|z
    · exact s'.irrefl _ q.1 (by have p := q.2.2.1; rwa [z] at p)
    exact s'.irrefl _ q.1 (s'.trans _ _ _ q.1 q.2.1 q.1 q.2.2.1 z)
  have r : j < u.r.p.cursor.atCut k x := (e.test _ q.2.1 b).mpr (.inl rfl)
  let α := last G
  have clk := u.r.clock c α (v.prefixes α)
  have step := Run.advance clk (s:=k) (t:=l) q.2.1 ⟨q.1,q.2.2⟩
    ((u.r.dom c α _ _).mpr b) ((u.r.dom c α _ _).mpr a')
  have eq : u.r.p.cursor.atCut k x = R.S (u.r.p.cursor.atCut l x) :=
    (step.resolve_left (ne_of_gt (le.trans_lt r))).1
  rw [eq,R.s] at r
  have h := le_antisymm le (R.M.lt_next_iff.mp r)
  exact ⟨e.named,seen,l,q,a',b,h,eq.trans (congrArg R.S h)⟩
end
end R5TRCursor
