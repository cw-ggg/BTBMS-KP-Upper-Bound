import R5TRAlignment
import R5TRTrack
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

/- Each stamp is indexed at its source. The log has one more entry. -/
def data (G : Ground M) (L D : M.N) (A : M.R) := G.pair (G.numeral (G.pack L D)) A

def stamp (G : Ground M) (α : M.R) := G.pair (G.numeral G.one) α

def free (G : Ground M) (α : M.R) := G.pair (G.numeral G.zero) α

def Prefix (R : RawModel M.pred) (G : Ground M) (i D E : M.N) (A B : M.R) :=
  (∀ j, j ≤ i → R.M.atIndex E j = R.M.atIndex D j) ∧ (∀ j, j < i → G.col B j = G.col A j)

def Closed (s a : M.N) := ∃ c, program pr_column R (R.pair (f.p.stateAt s) a) = R.S c ∧
  program pr_cut R c = R.zero

def Step (s a b : M.N) := ∃ c H,
  program pr_column R (R.pair (f.p.stateAt s) b) = R.S c ∧
  program pr_first R (program pr_cut R c) = R.S (R.pair (R.S (program pr_number R a)) H) ∧
  program pr_resolve R (R.pair b (program pr_number R a)) = R.S a

def Sent (s a b : M.N) (d α : M.R) := ∃ q token r j x k H,
  α = G.pair q token ∧ G.col q r = G.pair x (name G s a j d) ∧
  f.At s a j k H ∧ InHeight R (R.pair a j) b

def Issued (s a b : M.N) (d tag : M.R) :=
  (∃ token, tag = free G token) ∨ ∃ α, tag = stamp G α ∧ Sent f s a b d α

def Log (s L D : M.N) (A : M.R) := Closed f s (R.M.atIndex D 0) ∧ ∀ i, i < L →
  let a := R.M.atIndex D i
  let b := R.M.atIndex D (R.M.S i)
  Step f s a b ∧ ∃ E B, Prefix R G i D E A B ∧ Issued f s a b (data G i E B) (G.col A i)

def Registered (p : M.R) := ∃ s L D A, Log f s L D A ∧
  p = mother G s (R.M.atIndex D L) (data G L D A)

omit [LinearOrder M.N] [Zero M.N] in
theorem motherInj {s a t b : M.N} {d e : M.R}
    (h : mother G s a d = mother G t b e) : s = t ∧ a = b ∧ d = e := by
  obtain ⟨r,v⟩ := G.pair_eq h
  obtain ⟨u,w⟩ := pair_inj G.ar (G.numeral_inj r)
  exact ⟨u,w,v⟩

omit [LinearOrder M.N] [Zero M.N] in
theorem dataInj {L D K E : M.N} {A B : M.R}
    (h : data G L D A = data G K E B) : L = K ∧ D = E ∧ A = B := by
  obtain ⟨r,v⟩ := G.pair_eq h
  obtain ⟨u,w⟩ := pair_inj G.ar (G.numeral_inj r)
  exact ⟨u,w,v⟩

theorem sentOfStamp {s a b : M.N} {d α : M.R} (h : Issued f s a b d (stamp G α)) :
    Sent f s a b d α := by
  rcases h with ⟨_,e⟩|⟨_,e,u⟩
  · have t := G.numeral_inj (G.pair_eq e).1
    have l : M.pred lessIndex G.zero G.one := G.ar.lt_succ _
    rw [t] at l
    exact (G.ar.zero _ l).elim
  obtain rfl := (G.pair_eq e).2
  exact u

theorem step_iff (facts : Facts M) (s a b : M.N) :
    Step f s a b ↔ Link R (f.p.stateAt s) b a := by
  constructor
  · rintro ⟨c,H,u,v,w⟩
    exact ⟨c,_,H,_,u,v,rfl,w⟩
  rintro ⟨c,_,H,q,u,v,rfl,w⟩
  unfold Step
  rw [resolveNumber facts w]
  exact ⟨c,H,u,v,w⟩

variable {f} {s L D : M.N} {A : M.R}

def Log.record (h : Log f s L D A) (facts : Facts M) : Record f.p where
  time := s
  log := D
  last := L
  root := by obtain ⟨c,e,_⟩ := h.1; exact ⟨c,e⟩
  chain := fun i l => (step_iff f facts _ _ _).mp (h.2 i l).1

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
  obtain ⟨D,u,_⟩ := R.M.append 0 0 a
  exact ⟨D,G.numeral G.zero,⟨by rw [u]; exact e,
    fun j l => (not_lt.mpr (R.M.zero j) l).elim⟩,u⟩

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

end
end R5TRRegistration
