import R5TRRegistrationRows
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

/- A single update tests just the new edge and prefix equality. -/
def Grow (tag p y : M.R) := ∃ s L D A E B,
  let a := R.M.atIndex D L
  let b := R.M.atIndex E (R.M.S L)
  p = mother G s a (data G L D A) ∧ y = mother G s b (data G (R.M.S L) E B) ∧
  Prefix R G L E D B A ∧ G.col B L = tag ∧ Step f s a b ∧ Issued f s a b (data G L D A) tag

theorem growLow {X : Type} {Γ : Ctx M X} {tag p y : X → M.R}
    (t : Real Γ tag) (u : Real Γ p) (v : Real Γ y) :
    Simple Γ (fun w => Grow f (tag w) (p w) (y w)) := by
  unfold Grow
  simp only [←R.s,←f.p.succ]
  refine exN ?_
  intro _ _ _ r _ s
  refine exN ?_
  intro _ _ _ j _ n
  refine exN ?_
  intro _ _ _ k _ d
  refine exR ?_
  intro _ _ _ w _ x
  refine exN ?_
  intro _ _ _ l _ e
  refine exR ?_
  intro _ _ _ z _ b
  have i := l.trans z
  have h := w.trans i
  have c := k.trans h
  have o := j.trans c
  have q := r.trans o
  have s' := num (o.num s)
  have L := num (c.num n)
  have D := num (h.num d)
  have A := real (i.real x)
  have E := num (z.num e)
  have B := real b
  have a' := idxLow f D L
  have b' := idxLow f E (L.next G)
  have d' := dataLow G L D A
  exact ((u.comp q).eq (motherLow G s' a' d')).and (((v.comp q).eq
    (motherLow G s' b' (dataLow G (L.next G) E B))).and ((prefixLow f L E D B A).and
    (((G.col_def B L).eq (t.comp q)).and ((stepLow f s' a' b').and
    (issuedLow f s' a' b' d' (t.comp q))))))

theorem growCorrect {tag p y : M.R} (r : M.upper p (table f)) (e : Grow f tag p y) :
    M.upper y (table f) := by
  obtain ⟨s,L,D,A,E,B,rfl,rfl,u,v,w,z⟩ := e
  exact (table_iff f _).mpr ⟨s,_,E,B,(unpack f r).extend u rfl v w z,rfl⟩

def Root (G : Ground M) (p : M.R) := ∃ s a D A, p = mother G s a (data G G.zero D A)

omit [LinearOrder M.N] [Zero M.N] in
theorem rootLow (G : Ground M) : Unary (M:=M) (Root G) := by
  intro _ _ _ p
  refine exN ?_
  intro _ _ _ r _ s
  refine exN ?_
  intro _ _ _ j _ a
  refine exN ?_
  intro _ _ _ k _ d
  refine exR ?_
  intro _ _ _ w _ x
  have h := k.trans w
  have c := j.trans h
  exact (real ((r.trans c).real p)).eq (motherLow G (num (c.num s)) (num (h.num a))
    (dataLow G (Local.Num.const G.zero) (num (w.num d)) (real x)))

/- Only free first links can start at a closed root. Other edges must read
an actual mother stored in an earlier row of this chart. -/
def Update (H : M.F) (tag y : M.R) := ∃ p, M.upper p (table f) ∧ Grow f tag p y ∧
  ((Root G p ∧ ∃ tok, tag = free G tok) ∨ ∃ β, G.edge H β p)

theorem updateLow : Lower (M:=M) (Update f) := by
  intro _ _ _ _ _ h t y
  refine exR ?_
  intro _ _ _ i _ p
  refine (Simple.elem p (Term.const _)).and ((growLow f (real (i.real t)) (real p)
    (real (i.real y))).and (Simple.or ((rootLow G p).and (exR ?_)) (exR ?_)))
  · exact fun _ j _ tok => (real ((i.trans j).real t)).eq ((Real.const _).pair G (real tok))
  exact fun _ j _ b => G.edge_def ((i.trans j).fam h) b (j.real p)

theorem build {N : Axis M} (sch : RealClock.Scheme G) (paid : Paid N) :
    ∃ F, Chart G N (Update f) F := paid.recurse sch (updateLow f)

variable {f} {N : Axis M} {F : M.F} {tag y : M.R}

theorem chartAt (a : Chart G N (Update f) F) (u : N.has tag) :
    G.edge F tag y ↔ ∃ p, M.upper p (table f) ∧ Grow f tag p y ∧
      ((Root G p ∧ ∃ tok, tag = free G tok) ∨ ∃ β, G.edge F β p ∧ N.has β ∧ N.lt β tag) := by
  obtain ⟨H,e,b⟩ := a _ u
  rw [b]
  simp only [Update,e.read]

theorem chartRegistered (a : Chart G N (Update f) F) (u : N.has tag)
    (v : G.edge F tag y) : Registered f y := by
  obtain ⟨_,r,e,_⟩ := (chartAt a u).mp v
  exact (table_iff f y).mp (growCorrect f r e)

theorem addChild (facts : Facts M) (a : Chart G N (Update f) F) (u : N.has tag)
    {s L D b : M.N} {A : M.R} (h : Log f s L D A)
    (e : Step f s (R.M.atIndex D L) b)
    (z : Issued f s (R.M.atIndex D L) b (data G L D A) tag)
    (v : (L = G.zero ∧ ∃ tok, tag = free G tok) ∨
      ∃ β, G.edge F β (mother G s (R.M.atIndex D L) (data G L D A)) ∧ N.has β ∧ N.lt β tag) :
    ∃ E B, Log f s (R.M.S L) E B ∧ R.M.atIndex E (R.M.S L) = b ∧
      Prefix R G L E D B A ∧ G.col B L = tag ∧
      G.edge F tag (mother G s b (data G (R.M.S L) E B)) := by
  obtain ⟨E,B,r,i,p,t⟩ := h.push facts e z
  refine ⟨E,B,r,i,p,t,(chartAt a u).mpr ⟨_,(table_iff f _).mpr ⟨s,L,D,A,h,rfl⟩,
    ⟨s,L,D,A,E,B,rfl,?_,p,t,?_,?_⟩,?_⟩⟩
  · rw [i]
  · rwa [i]
  · rwa [i]
  rcases v with ⟨l,tok⟩|h'
  · exact .inl ⟨⟨_,_,_,_,by rw [l]⟩,tok⟩
  exact .inr h'

end
end R5TRRegistration
