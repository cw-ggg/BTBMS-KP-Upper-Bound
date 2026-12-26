import R5TRCursorGrade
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
variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} {f : Frame path R} {facts : Facts M} {a : Start f facts}
open R5TRTrack R5WCode
variable {x : M.R} {n : ℕ} {s : Stage G} {u : Program.State a s}

theorem endLow (f : Frame path R) (n : ℕ) {x : X → M.R} (h : Real Γ x) :
    Local.Num Γ (fun w => endAt f n (x w)) := by
  unfold endAt R5TRTerminal.pos
  rw [←f.p.pack]
  exact appLow (R:=R) (program_pr R5TRTerminal.pr_cursor) ((colLow f h).pair G (Local.Num.const _))

def dye (G : Ground M) : ℕ → M.N → M.R → M.R :=
  Nat.rec (motive:=fun _ => M.N → M.R → M.R) (fun _ _ => G.numeral G.zero)
    (fun n prev g y => if g = grade G n then right G y else left G (prev g y))

omit [Zero M.N] in
theorem dyeSucc (G : Ground M) (n : ℕ) (g : M.N) (y : M.R) :
    dye G (n+1) g y = if g = grade G n then right G y else left G (dye G n g y) := rfl

omit [Zero M.N] in
theorem dyeLow (n : ℕ) {g : X → M.N} {y : X → M.R} (h : Local.Num Γ g) (k : Real Γ y) :
    Real Γ (fun z => dye G n (g z) (y z)) := by
  induction n with
  | zero => exact Real.const _
  | succ n ih =>
    simp only [dyeSucc]
    exact branch (h.eq (Local.Num.const _)) ((Real.const _).pair G k) ((Real.const _).pair G ih)

def Pigment (a : Start f facts) (n : ℕ) (x : M.R) (j : M.N) (c : M.R) :=
  ∃ i b d k H y, x = name G i b (limit R (col f x)) d ∧ f.At i b j k H ∧
    a.D.Whole R (mother G i b d) b H y ∧ c = dye G n ((readings path).level H) y

theorem pigmentLow (a : Start f facts) (n : ℕ) {x c : X → M.R} {j : X → M.N}
    (hx : Real Γ x) (hj : Local.Num Γ j) (hc : Real Γ c) :
    Simple Γ (fun z => Pigment a n (x z) (j z) (c z)) := by
  refine exN ?_
  intro _ _ _ r _ i
  refine exN ?_
  intro _ _ _ k _ b
  refine exR ?_
  intro _ _ _ p _ d
  refine exN ?_
  intro _ _ _ q _ t
  refine exN ?_
  intro _ _ _ u _ h
  refine exR ?_
  intro _ _ _ v _ y
  have l := u.trans v
  have m := q.trans l
  have o := p.trans m
  have g := k.trans o
  have z := r.trans g
  have x' := hx.comp z
  have i' := num (g.num i)
  have b' := num (o.num b)
  have d' := real (m.real d)
  have h' := num (v.num h)
  exact (x'.eq (nameLow i' b' (appLow (R:=R) (program_pr pr_zeros) (colLow f x')) d')).and
    ((f.atLow i' b' (hj.comp z) (num (l.num t)) h').and
      ((a.D.wholeLow R (((i'.pair G b').numeral G).pair G d') b' h' (real y)).and
        ((hc.comp z).eq (dyeLow n (levelLow (path:=path) R h') (real y)))))

theorem pigmentAt {i b j k H : M.N} {d c : M.R}
    (e : x = name G i b (limit R (col f x)) d) (v : f.At i b j k H) :
    Pigment a n x j c ↔ c = dye G n ((readings path).level H) (Span.key a x j) := by
  refine ⟨?_,fun eq => ⟨i,b,d,k,H,_,e,v,Span.keyAt e v,eq⟩⟩
  rintro ⟨_,_,_,_,J,y,g,p,h,rfl⟩
  obtain ⟨rfl,rfl,_,rfl⟩ := nameInj (e.symm.trans g)
  have t := congrArg R.right (R.succ_injective (Eq.trans (Eq.symm p) v))
  rw [R.right_pair,R.right_pair] at t
  subst J
  rw [(a.D.existsWhole _ _ _ _).unique h (Span.keyAt (a:=a) e v)]

theorem selected {J : Program a} (v : J.Trace n s u) {i b j k H : M.N} {d : M.R}
    (y : G.edge (a.prev s) (last G) x) (e : x = name G i b (limit R (col f x)) d)
    (h : f.At i b j k H) (z : (readings path).level H < grade G n) :
    s.colors.has (dye G n ((readings path).level H) (Span.key a x j)) := by
  induction v with
  | origin => exact rfl
  | @push n s u v K pay t ih =>
    let w := u.push J n K pay t
    have old : G.edge (a.prev s) (last G) x := by
      have a' := (w.r.sound.prev _ w.r.lastAt.mem _ ((w.out x).mp y)).1
      exact (u.out x).mpr ((u.r.p.markL _ _ _).mp (a'.2 _ (lhs _ u.r.lastAt.mem)
        (cross u.r.lastAt.mem (show (a.segment n s).has (last G) from .inr ⟨_,rfl,rfl⟩))))
    rw [dyeSucc]
    have z : M.pred lessIndex ((readings path).level H) (grade G (n+1)) := by rw [R.less]; exact z
    rcases Words.beforeNext G (n:=grade G n) z with l|l
    · rw [R.less] at l
      rw [if_neg (ne_of_lt l)]
      exact lhs _ (ih old l)
    rw [if_pos l]
    apply rhs
    have sel : M.upper (mother G i b d) (a.mothersOf s) :=
      (a.mem s _).mpr ⟨limit R (col f x),by rw [e] at old; exact old⟩
    exact ⟨_,j,(a.D.read f n _ _ _ _).mpr ⟨sel,_,_,_,_,_,rfl,h,l,Span.keyAt e h⟩⟩

theorem colours {J : Program a} (v : J.Trace n s u) (y : G.edge (a.prev s) (last G) x)
    {j : M.N} (l : j < endAt f (n+1) x) :
    ∃ c, Pigment a (n+1) x j c ∧ (sum G s.colors (a.rows n s).colors).has c ∧
      (j = endAt f n x → ∃ b, (a.rows n s).colors.has b ∧ c = right G b) := by
  have src := u.r.sound.source _ (u.r.sound.prev _ u.r.lastAt.mem _ ((u.out x).mp y)).1.1
  obtain ⟨i,b,d,e,h⟩ := R5TRBooks.source f ((domainAt _ _ _ _).mp src).1
  obtain ⟨k,H,p⟩ := slotBelow facts l
  have g : f.At i b j k H := (slot_of_column R facts h j).trans p
  have z : (readings path).level H < grade G (n+1) := by
    change R5TRRank.level.get G.ar.raw H < _
    rw [R5TRRank.level.agree G.ar.raw R.toRaw]
    exact R5TRTerminal.before_cursor facts l p
  refine ⟨_,(pigmentAt e g).mpr rfl,?_⟩
  rw [dyeSucc]
  have z : M.pred lessIndex ((readings path).level H) (grade G (n+1)) := by rw [R.less]; exact z
  rcases Words.beforeNext G (n:=grade G n) z with lt|eq
  · rw [R.less] at lt
    rw [if_neg (ne_of_lt lt)]
    refine ⟨lhs _ (selected v y e g lt),fun a' => ?_⟩
    have h' := R5TRTerminal.head_spec f facts (g:=grade G n) (j:=j) (k:=k) (H:=H)
      ⟨_,h,a'.symm,by rw [R5TRTerminal.drop_read facts]; exact p⟩
    exact (h'.2.1 (by rw [R.less]; exact lt)).elim
  rw [if_pos eq]
  have sel : M.upper (mother G i b d) (a.mothersOf s) :=
    (a.mem s _).mpr ⟨limit R (col f x),by rw [e] at y; exact y⟩
  have mem : (a.rows n s).colors.has (Span.key a x j) :=
    ⟨_,j,(a.D.read f n _ _ _ _).mpr ⟨sel,_,_,_,_,_,rfl,g,eq,Span.keyAt e g⟩⟩
  exact ⟨rhs _ mem,fun _ => ⟨_,mem,rfl⟩⟩
end
end R5TRCursor
