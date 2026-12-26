import R5TRExtraLogBase
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace R5TRExtraLog
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5WCode Encodable Denumerable
open OmegaY.PTO.Gap.SetTree (Term pair_inj)
open R5TRRegistration (Prefix data free stamp Closed Step Sent step_iff motherInj dataInj
  idxLow closedLow stepLow prefixLow dataLow motherLow sentLow Root rootLow)
open R5TRLater.Proposal (Extra)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R)

variable {f} {s L D : M.N} {A : M.R}

/-- Every old registration retains precisely the same address and stamp vectors. -/
theorem ofOld (h : R5TRRegistration.Log f s L D A) : Log f s L D A := by
  refine ⟨h.1,fun i l => ?_⟩
  obtain ⟨k,E,B,p,z⟩ := h.2 i l
  refine ⟨k,E,B,p,?_⟩
  rcases z with t|⟨α,e,w⟩
  · exact .inl t
  exact .inr ⟨α,e,.inl w⟩

theorem Log.live (h : Log f s L D A) (facts : Facts M) :
    f.p.stateAt s ≠ R.zero ∧ exec R R.zero (f.p.stateAt s) (f.p.indexAt s) =
      R.S (f.p.stateAt (G.succ s)) ∧ ∃ c,
      program pr_column R (R.pair (f.p.stateAt s) (R.M.atIndex D L)) = R.S c := by
  obtain ⟨u,v⟩ := f.p.action facts s
  refine ⟨u,v,?_⟩
  rcases view R L with e|⟨i,e⟩
  · rw [e,R.z]; exact (h.record facts).root
  rw [e,R.s] at h ⊢
  obtain ⟨c,_,a,_⟩ := (h.2 i (R.M.lt_next _)).1
  exact ⟨c,a.trans (congrFun R.s c)⟩

theorem Log.prefix (h : Log f s L D A) {i E : M.N} {B : M.R} (u : i ≤ L)
    (p : Prefix R G i D E A B) : Log f s i E B := by
  refine ⟨by rw [p.1 _ (R.M.zero _)]; exact h.1,fun j t => ?_⟩
  dsimp only
  rw [p.1 _ t.le,p.1 _ ((R.M.next _ _).mpr t),p.2 _ t]
  obtain ⟨k,C,V,w,e⟩ := h.2 j (t.trans_le u)
  exact ⟨k,C,V,⟨fun l a => (w.1 _ a).trans (p.1 _ (a.trans t.le)).symm,
    fun l a => (w.2 _ a).trans (p.2 _ (a.trans t)).symm⟩,e⟩

theorem beginLog (f : Frame path R) {a : M.N} (e : Closed f s a) :
    ∃ D A, Log f s 0 D A ∧ R.M.atIndex D 0 = a := by
  obtain ⟨D,A,l,u⟩ := R5TRRegistration.beginLog f e
  exact ⟨D,A,ofOld l,u⟩

theorem Log.extend (h : Log f s L D A) {b E : M.N} {tag B : M.R}
    (p : Prefix R G L E D B A) (atB : R.M.atIndex E (R.M.S L) = b) (t : G.col B L = tag)
    (k : Step f s (R.M.atIndex D L) b)
    (z : Issued f s (R.M.atIndex D L) b (data G L D A) tag) : Log f s (R.M.S L) E B := by
  have old (j) (l : j ≤ L) := (p.1 j l).symm
  refine ⟨by rw [old _ (R.M.zero _)]; exact h.1,fun j l => ?_⟩
  dsimp only
  rcases R.M.cleave l with x|rfl
  · rw [old _ x.le,old _ ((R.M.next _ _).mpr x),←p.2 _ x]
    obtain ⟨r,E,C,y,g⟩ := h.2 j x
    exact ⟨r,E,C,⟨fun i a => (y.1 _ a).trans (p.1 _ (a.trans x.le)),
      fun i a => (y.2 _ a).trans (p.2 _ (a.trans x))⟩,g⟩
  rw [old _ le_rfl,atB,t]
  exact ⟨k,_,_,p,z⟩

theorem Log.push (h : Log f s L D A) (facts : Facts M) {b : M.N} {tag : M.R}
    (k : Step f s (R.M.atIndex D L) b)
    (z : Issued f s (R.M.atIndex D L) b (data G L D A) tag) :
    ∃ E B, Log f s (R.M.S L) E B ∧ R.M.atIndex E (R.M.S L) = b ∧
      Prefix R G L E D B A ∧ G.col B L = tag := by
  obtain ⟨c,H,col,cut,w⟩ := k
  obtain ⟨u,_,ul,ub,v⟩ := (h.record facts).attach col cut rfl w
  change u.last = R.M.S L at ul
  have atB : R.M.atIndex u.log (R.M.S L) = b := by rw [←ul]; exact ub
  have old (j) (l : j ≤ L) : R.M.atIndex u.log j = R.M.atIndex D j :=
    ((u.key_eq _ _ _).mp (v j l)).2
  obtain ⟨B,t,pre⟩ := G.change A L tag
  have p : Prefix R G L u.log D B A := ⟨fun j l => (old _ l).symm,
    fun j l => (pre _ l.ne).symm⟩
  exact ⟨u.log,B,h.extend p atB t ⟨c,H,col,cut,w⟩ z,atB,p,t⟩

variable (f)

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

/-- The free first row writes every physical edge from a closed root. -/
theorem firstEdge (facts : Facts M) (c : Chart G N (Update f) F) {a b : M.N} {tok : M.R}
    (u : N.has (free G tok)) (cl : Closed f s a) (e : Step f s a b) :
    ∃ E B, Log f s (R.M.S 0) E B ∧ R.M.atIndex E 0 = a ∧ R.M.atIndex E (R.M.S 0) = b ∧
      G.col B 0 = free G tok ∧ G.edge F (free G tok) (mother G s b (data G (R.M.S 0) E B)) := by
  obtain ⟨D,A,p,eq⟩ := beginLog f cl
  have zero : (0 : M.N) = G.zero := R.z.symm.trans f.p.zero.symm
  rw [←eq] at e
  obtain ⟨E,B,l,atB,pre,t,w⟩ := addChild facts c u p e (.inl ⟨_,rfl⟩) (.inl ⟨zero,_,rfl⟩)
  exact ⟨E,B,l,(pre.1 _ le_rfl).symm.trans eq,atB,t,w⟩

/-- Extension out of an actual earlier edge. Its payload determines the source log. -/
theorem extendEdge (facts : Facts M) (c : Chart G N (Update f) F) {a b : M.N} {d β α : M.R}
    (prev : N.has β) (old : G.edge F β (mother G s a d))
    (u : N.has (stamp G α)) (lt : N.lt β (stamp G α))
    (st : Step f s a b) (z : Dispatch f s a b d α) :
    ∃ L D A E B, d = data G L D A ∧ R.M.atIndex D L = a ∧
      Log f s (R.M.S L) E B ∧ Prefix R G L E D B A ∧ R.M.atIndex E (R.M.S L) = b ∧
      G.col B L = stamp G α ∧ G.edge F (stamp G α) (mother G s b (data G (R.M.S L) E B)) := by
  obtain ⟨_,L,D,A,h,e⟩ := chartRegistered c prev old
  obtain ⟨rfl,rfl,rfl⟩ := motherInj e
  obtain ⟨E,B,l,atB,pre,t,w⟩ := addChild facts c u h st (.inr ⟨_,rfl,z⟩) (.inr ⟨β,old,prev,lt⟩)
  exact ⟨L,D,A,E,B,rfl,rfl,l,pre,atB,t,w⟩

end
end R5TRExtraLog
