import R5TRRegistrationBase
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace R5TRRegistration
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5WCode Encodable Denumerable
open OmegaY.PTO.Gap.SetTree (Term pair_inj)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R)

variable {X : Type} {Γ : Ctx M X} {s i a b L D E : X → M.N} {A B : X → M.R}

include f in
theorem idxLow (d : Local.Num Γ D) (u : Local.Num Γ i) :
    Local.Num Γ (fun w => R.M.atIndex (D w) (i w)) := by
  have h := appLow (R:=R) Raw.PR.id.lookup (d.pair G u)
  unfold Ground.pack at h
  simp only [f.p.pack,R.get] at h
  exact h

omit [LinearOrder M.N] [Zero M.N] in
theorem dataLow (G : Ground M) (l : Local.Num Γ L) (d : Local.Num Γ D) (v : Real Γ A) :
    Real Γ (fun w => data G (L w) (D w) (A w)) := ((l.pair G d).numeral G).pair G v

omit [LinearOrder M.N] [Zero M.N] in
theorem motherLow (G : Ground M) (l : Local.Num Γ L) (d : Local.Num Γ D) (v : Real Γ A) :
    Real Γ (fun w => mother G (L w) (D w) (A w)) := ((l.pair G d).numeral G).pair G v

include f in
theorem prefixLow (u : Local.Num Γ i) (d : Local.Num Γ D) (e : Local.Num Γ E)
    (v : Real Γ A) (z : Real Γ B) : Simple Γ (fun w => Prefix R G (i w) (D w) (E w) (A w) (B w)) := by
  unfold Prefix
  simp only [←not_lt,←R.less]
  refine Simple.and (allN ?_) (allN ?_)
  · intro _ _ _ p _ h
    exact ((u.comp p).lt (num h)).neg.imp
      ((idxLow f (e.comp p) (num h)).eq (idxLow f (d.comp p) (num h)))
  intro _ _ _ p _ h
  exact ((num h).lt (u.comp p)).imp
    ((G.col_def (z.comp p) (num h)).eq (G.col_def (v.comp p) (num h)))

theorem closedLow (t : Local.Num Γ s) (u : Local.Num Γ a) :
    Simple Γ (fun w => Closed f (s w) (a w)) := by
  unfold Closed
  rw [←f.p.pack,←f.p.succ]
  refine exN ?_
  intro _ _ _ p _ h
  exact ((appLow (R:=R) (program_pr pr_column) (((f.stateLow t).pair G u).comp p)).eq
    ((num h).next G)).and ((appLow (R:=R) (program_pr pr_cut) (num h)).eq (Local.Num.const _))

theorem stepLow (t : Local.Num Γ s) (u : Local.Num Γ a) (v : Local.Num Γ b) :
    Simple Γ (fun w => Step f (s w) (a w) (b w)) := by
  unfold Step
  rw [←f.p.pack,←f.p.succ]
  refine exN ?_
  intro _ _ _ p _ h
  refine exN ?_
  intro _ _ _ q _ j
  have l := p.trans q
  have c := num (q.num h)
  have n := appLow (R:=R) (program_pr pr_number) (u.comp l)
  exact ((appLow (R:=R) (program_pr pr_column) (((f.stateLow t).pair G v).comp l)).eq
    (c.next G)).and (((appLow (R:=R) (program_pr pr_first)
    (appLow (R:=R) (program_pr pr_cut) c)).eq (((n.next G).pair G (num j)).next G)).and
    ((appLow (R:=R) (program_pr pr_resolve) ((v.comp l).pair G n)).eq ((u.comp l).next G)))

theorem sentLow (t : Local.Num Γ s) (u : Local.Num Γ a) (v : Local.Num Γ b)
    (d : Real Γ A) (y : Real Γ B) :
    Simple Γ (fun w => Sent f (s w) (a w) (b w) (A w) (B w)) := by
  refine exR ?_
  intro _ _ _ p _ q
  refine exR ?_
  intro _ _ _ r _ token
  refine exN ?_
  intro _ _ _ z _ n
  refine exN ?_
  intro _ _ _ k _ j
  refine exR ?_
  intro _ _ _ m₁ _ x
  refine exN ?_
  intro _ _ _ m₂ _ g
  refine exN ?_
  intro _ _ _ m₃ _ h
  have m₄ := m₂.trans m₃
  have l := m₁.trans m₄
  have i := k.trans l
  have o := z.trans i
  have b' := r.trans o
  have a' := p.trans b'
  have q' := real (b'.real q)
  have s' := t.comp a'
  have u' := u.comp a'
  have j' := num (l.num j)
  exact ((y.comp a').eq (q'.pair G (real (o.real token)))).and
    (((G.col_def q' (num (i.num n))).eq ((real (m₄.real x)).pair G
      (nameLow s' u' j' (d.comp a')))).and
    ((f.atLow s' u' j' (num (m₃.num g)) (num h)).and (f.inLow u' j' (v.comp a'))))

theorem issuedLow (t : Local.Num Γ s) (u : Local.Num Γ a) (v : Local.Num Γ b)
    (d : Real Γ A) (y : Real Γ B) :
    Simple Γ (fun w => Issued f (s w) (a w) (b w) (A w) (B w)) := by
  refine Simple.or (exR ?_) (exR ?_)
  · exact fun _ p _ x => (y.comp p).eq ((Real.const _).pair G (real x))
  intro _ _ _ p _ x
  exact ((y.comp p).eq ((Real.const _).pair G (real x))).and
    (sentLow f (t.comp p) (u.comp p) (v.comp p) (d.comp p) (real x))

theorem logLow (t : Local.Num Γ s) (l : Local.Num Γ L) (d : Local.Num Γ D) (v : Real Γ A) :
    Simple Γ (fun w => Log f (s w) (L w) (D w) (A w)) := by
  unfold Log
  simp only [←R.less,←R.s,←f.p.succ]
  refine (closedLow f t (idxLow f d (Local.Num.const 0))).and (allN ?_)
  intro _ _ _ p _ x
  have j := num x
  have a' := idxLow f (d.comp p) j
  have b' := idxLow f (d.comp p) (j.next G)
  refine (j.lt (l.comp p)).imp ((stepLow f (t.comp p) a' b').and (exN ?_))
  intro _ _ _ q _ e
  refine exR ?_
  intro _ _ _ r _ y
  have k := q.trans r
  have m' := p.trans k
  have i' := j.comp k
  have e' := num (r.num e)
  exact (prefixLow f i' (d.comp m') e' (v.comp m') (real y)).and
    (issuedLow f (t.comp m') (a'.comp k) (b'.comp k) (dataLow G i' e' (real y))
      (G.col_def (v.comp m') i'))

theorem registeredLow : Unary (M:=M) (Registered f) := by
  intro _ _ _ z
  refine exN ?_
  intro _ _ _ p _ t
  refine exN ?_
  intro _ _ _ q _ l
  refine exN ?_
  intro _ _ _ r _ d
  refine exR ?_
  intro _ _ _ k _ v
  have m' := r.trans k
  have n' := q.trans m'
  have s' := num (n'.num t)
  have l' := num (m'.num l)
  have d' := num (k.num d)
  exact (logLow f s' l' d' (real v)).and ((real ((p.trans n').real z)).eq
    (motherLow G s' (idxLow f d' l') (dataLow G l' d' (real v))))

def table := (unary_family G.low (registeredLow f)).choose

theorem table_iff (p : M.R) : M.upper p (table f) ↔ Registered f p :=
  (unary_family G.low (registeredLow f)).choose_spec p

end
end R5TRRegistration
