import R5TRDictionaryLift
import R5TRCursorLocal
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
namespace R5TRDictionary
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame R5TRReadback
open R5TRAssembly R5TRHigher R5TRHigher.Join R5TRCursor R5TRBooks
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}
  {a : Start f facts} {s : Stage G} {u : Program.State a s} {J : Program a}
  {n : ℕ} {p x y : M.R} {b H i j k : M.N}
open R5TRPropagate (limit entry)
open R5TRTrack (slot_of_column)
variable {w v c : M.R} {A B : Axis M}

structure Hit (a : Start f facts) (n : ℕ) (A : Axis M) (x : M.R) (i j : M.N)
    (w v c : M.R) : Prop where
  read : decode a n c = Span.key a x i
  push : ∃ u, (words G A).has u ∧ (words G A).has v ∧ Push G (alphabet G A) (stop G) u c v ∧
    (words G A).lt u w ∧ ((v = w ∧ i < j) ∨ (words G A).lt w v)

theorem Hit.lift (B : Axis M) (hw : (words G A).has w)
    (hit : Hit a n A x i j w v c) : Hit a (n+1) (sum G A B) x i j (liftWord G w) (liftWord G v) (liftLetter G c) := by
  obtain ⟨r,u,hu,hv,t,⟨l,o⟩,d⟩ := hit
  have nz : c ≠ stop G := by
    obtain ⟨k,⟨_,lt⟩,rfl,_⟩ := t
    intro e
    exact least _ _ _ (hu.1 k) (by rwa [e] at lt)
  refine ⟨(decodeRaise a n nz).trans r,_,liftHas hu B,liftHas hv B,liftPush hu hv B t,
    ⟨l,liftWins hu hw B o⟩,?_⟩
  rcases d with ⟨rfl,k⟩|⟨k,b⟩
  · exact .inl ⟨rfl,k⟩
  exact .inr ⟨_,liftWins hw hv B b⟩

omit [LinearOrder M.N] [Zero M.N] in
theorem earlier {L H : Axis M} (e : Seen (cuts G L H) (tick G v true) (tick G w false)) :
    (words G (sum G L H)).lt v w := by
  rcases e with eq|lt
  · exact (Join.apart _ _ (G.pair_eq (G.pair_eq eq).2).2.symm).elim
  obtain ⟨_,_,_,_,r,t,l⟩ := unlow lt
  obtain ⟨rfl,rfl⟩ := G.pair_eq r
  obtain ⟨rfl,rfl⟩ := G.pair_eq t
  exact l.resolve_right fun h => back h.2

omit [LinearOrder M.N] [Zero M.N] in
theorem blankLt {L H : Axis M} (hit : involves G H w) (hw : (words G (sum G L H)).has w) :
    (words G (sum G L H)).lt (blank G) w := by
  obtain ⟨i,b,v,e⟩ := hit
  refine ⟨G.zero,fun _ l => (G.ar.zero _ l).elim,?_⟩
  rw [blankAt]
  rcases hw.1 G.zero with ⟨_,h,t⟩|⟨_,h,t⟩
  · rw [show _ = G.numeral G.zero from h] at t
    have pos : M.pred lessIndex G.zero i := by
      rcases Words.triN G G.zero i with l|rfl|l
      · exact l
      · exact (Join.apart _ _ (t.trans e)).elim
      exact (G.ar.zero _ l).elim
    exact (hw.2.1 _ _ pos (by rw [←t,e]; exact cross rfl (rhs _ v))).elim
  rw [←t]; exact cross rfl h

local notation "D" => a.segment n s
local notation "Y" => Rows.colors (a.rows n s)
local notation "S" => sum G s.colors Y
local notation "W" => words G S
variable {d : Setup a n s}

theorem previous (h : Tape a n s x (R5TRCursor.endAt f (n+1) x) (d.tape x))
    (hw : (W).has w) (hit : involves G Y w) :
    let i := d.read (tick G w false) x
    (W).has (G.col (d.tape x) i) ∧ (W).lt (G.col (d.tape x) i) w := by
  dsimp only
  obtain ⟨lo,hi⟩ := d.bounds (tick G w false) x
  rcases lo.eq_or_lt with eq|lt
  · rw [←eq,h.1]; exact ⟨emptyWord _ _,blankLt hit hw⟩
  refine ⟨(priorCell h lt hi).1,?_⟩
  obtain ⟨k,e⟩ := (G.ar.pred (d.read (tick G w false) x)).resolve_left (by
    intro e; rw [e,f.p.zero,R.z] at lt; exact (R.M.zero _).not_gt lt)
  have l := G.ar.lt_succ k
  rw [R.less,e] at l
  have t := (d.spec _ _).2 _ l
  have q : R5TRCursor.endAt f n x ≤ k := by
    rw [←e,f.p.succ,R.s] at lt
    exact R.M.lt_next_iff.mp lt
  rw [←e]; exact earlier (t.resolve_left (not_lt.mpr q)).2

theorem inside (g : (a.B w).head R x i k H) (z : R5TRRank.level.get R.toRaw H < grade G n)
    (hi : i ≤ R5TRCursor.endAt f n x) : i < R5TRCursor.endAt f n x := by
  apply lt_of_le_of_ne hi
  rintro rfl
  change entry R (col f x) (R5TRTerminal.pos R (col f x) (grade G n)) = _ at g
  rcases R5TRTerminal.at_cursor (R:=R) facts (col f x) (grade G n) with e|⟨q,J,y,t⟩
  · rw [e,entry,R5TRTerminal.end_read facts,←f.p.zero,←f.p.succ] at g
    exact G.ar.succ_ne _ g.symm
  have p := congrArg R.right (R.succ_injective (g.symm.trans y))
  rw [R.right_pair,R.right_pair] at p
  exact t (p ▸ z)

theorem localHit (tr : J.Trace n s u) (pay : Paid Y) (sel : G.edge (a.prev s) (R5TRPropagate.last G) x)
    (hw : (W).has w) (hit : involves G Y w) (eq : i = d.read (tick G w false) x)
    {α : M.R} (g : (a.B α).head R x i k H) (z : R5TRRank.level.get R.toRaw H < grade G (n+1)) :
    Hit a (n+1) S x i (d.read (tick G w true) x) w (d.word x i)
      (right G (dye G (n+1) ((readings path).level H) (Span.key a x i))) := by
  subst i
  have h := d.loaded tr sel
  have src := u.r.sound.source _ (u.r.sound.prev _ u.r.lastAt.mem _ ((u.out x).mp sel)).1.1
  obtain ⟨s',b,r,e,l⟩ := R5TRBooks.source f ((domainAt _ _ _ _).mp src).1
  have y : f.At s' b (d.read (tick G w false) x) k H := (slot_of_column R facts l _).trans g
  have lo := (d.bounds (tick G w false) x).1
  have hi := inside g z (d.bounds _ _).2
  obtain ⟨m,⟨b',v,p⟩,c,r,t⟩ := h.2 _ hi lo
  rw [(pigmentAt e y).mp r] at t
  obtain ⟨hu,lt⟩ := previous h hw hit
  refine ⟨readDye (Span.keyAt e y) ?_,_,hu,m,t,lt,?_⟩
  · change R5TRRank.level.get G.ar.raw _ < _
    rwa [R5TRRank.level.agree G.ar.raw R.toRaw]
  have paid := wordsPaid G _ (sumPaid G _ _ u.paid pay)
  have cuts' := cutsPaid G _ _ a.w u.paid pay
  have t' := (IsRight.atWord (G:=G) (L:=s.colors) (H:=Y) hw hit).adj.choose_spec.2.1
  rcases paid.order.tri _ _ m hw with lesser|same|greater
  · apply False.elim ((d.spec _ _).1 (.inr ⟨hi,.inr ?_⟩))
    exact .inl ⟨⟨_,⟨_,_,rfl,⟨m,_,b',v,p⟩,.inr ⟨_,rfl,rfl⟩⟩,rfl⟩,
      .inr ⟨_,_,⟨_,_,_,_,rfl,rfl,.inl lesser⟩,rfl,rfl⟩⟩
  · exact .inl ⟨same,(Setup.passed h paid cuts' t' lo hi).mpr (.inl (congrArg (fun y => tick G y true) same))⟩
  exact .inr greater
end
end R5TRDictionary
