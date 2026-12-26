import R5TRSiblingNames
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
open R5TRAssembly.Request (allSlots)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R)

/-- An unrestricted request identifies a mother, independently of the destination.
The clock, the earlier write and the physical step are checked by Update and Grow. -/
def Unrestricted (G : Ground M) (s a : M.N) (d α : M.R) :=
  ∃ q tok i, α = G.pair (allSlots G q) tok ∧ G.col (G.col q i) G.zero = mother G s a d

def Dispatch (s a b : M.N) (d α : M.R) := Sent f s a b d α ∨ Unrestricted G s a d α

def Issued (s a b : M.N) (d tag : M.R) :=
  (∃ token, tag = free G token) ∨ ∃ α, tag = stamp G α ∧ Dispatch f s a b d α

def Log (s L D : M.N) (A : M.R) := Closed f s (R.M.atIndex D 0) ∧ ∀ i, i < L →
  let a := R.M.atIndex D i
  let b := R.M.atIndex D (R.M.S i)
  Step f s a b ∧ ∃ E B, Prefix R G i D E A B ∧ Issued f s a b (data G i E B) (G.col A i)

def Registered (p : M.R) := ∃ s L D A, Log f s L D A ∧
  p = mother G s (R.M.atIndex D L) (data G L D A)

theorem dispatchOfStamp {s a b : M.N} {d α : M.R} (h : Issued f s a b d (stamp G α)) :
    Dispatch f s a b d α := by
  rcases h with ⟨_,e⟩|⟨_,e,u⟩
  · have t := G.numeral_inj (G.pair_eq e).1
    have l : M.pred lessIndex G.zero G.one := G.ar.lt_succ _
    rw [t] at l
    exact (G.ar.zero _ l).elim
  obtain rfl := (G.pair_eq e).2
  exact u

theorem ordinary {s a b : M.N} {d q tok : M.R} {T : Rows G} (h : R5TRReadback.Presentation T q) :
    Dispatch f s a b d (G.pair q tok) ↔ Sent f s a b d (G.pair q tok) := by
  refine or_iff_left ?_
  rintro ⟨w,_,_,e,_⟩
  obtain rfl := (G.pair_eq e).1
  exact R5TRLater.Proposal.distinct T w h

theorem ofExtra {s a b : M.N} {d α : M.R} (h : Extra f s a b d α) : Dispatch f s a b d α := by
  obtain ⟨q,tok,i,e,r,_⟩ := h
  exact .inr ⟨q,tok,i,e,r⟩

variable {X : Type} {Γ : Ctx M X} {s i a b L D E : X → M.N} {A B : X → M.R}

omit [LinearOrder M.N] [Zero M.N] in
theorem unrestrictedLow (G : Ground M) (t : Local.Num Γ s) (u : Local.Num Γ a)
    (d : Real Γ A) (y : Real Γ B) :
    Simple Γ (fun w => Unrestricted G (s w) (a w) (A w) (B w)) := by
  refine exR ?_
  intro _ _ _ k _ q
  refine exR ?_
  intro _ _ _ h _ tok
  refine exN ?_
  intro _ _ _ l _ i
  have p := h.trans l
  have e := k.trans p
  have Q := real (p.real q)
  exact ((y.comp e).eq ((R5TRAssembly.Request.low G Q).pair G (real (l.real tok)))).and
    ((G.col_def (G.col_def Q (num i)) (Local.Num.const _)).eq
      (motherLow G (t.comp e) (u.comp e) (d.comp e)))

theorem issuedLow (t : Local.Num Γ s) (u : Local.Num Γ a) (v : Local.Num Γ b)
    (d : Real Γ A) (y : Real Γ B) :
    Simple Γ (fun w => Issued f (s w) (a w) (b w) (A w) (B w)) := by
  refine Simple.or (exR ?_) (exR ?_)
  · exact fun _ p _ x => (y.comp p).eq ((Real.const _).pair G (real x))
  intro _ _ _ p _ x
  exact ((y.comp p).eq ((Real.const _).pair G (real x))).and
    ((sentLow f (t.comp p) (u.comp p) (v.comp p) (d.comp p) (real x)).or
      (unrestrictedLow G (t.comp p) (u.comp p) (d.comp p) (real x)))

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

theorem unpack {s L D : M.N} {A : M.R}
    (h : M.upper (mother G s (R.M.atIndex D L) (data G L D A)) (table f)) : Log f s L D A := by
  obtain ⟨_,_,_,_,w,z⟩ := (table_iff f _).mp h
  obtain ⟨rfl,_,e⟩ := motherInj z
  obtain ⟨rfl,rfl,rfl⟩ := dataInj e
  exact w

/- A single update tests just the new edge and prefix equality. -/
def Grow (tag p y : M.R) := ∃ s L D A E B,
  let a := R.M.atIndex D L
  let b := R.M.atIndex E (R.M.S L)
  p = mother G s a (data G L D A) ∧ y = mother G s b (data G (R.M.S L) E B) ∧
  Prefix R G L E D B A ∧ G.col B L = tag ∧ Step f s a b ∧ Issued f s a b (data G L D A) tag

/- Only free first links can start at a closed root. Other edges must read
an actual mother stored in an earlier row of this chart. -/
def Update (H : M.F) (tag y : M.R) := ∃ p, M.upper p (table f) ∧ Grow f tag p y ∧
  ((Root G p ∧ ∃ tok, tag = free G tok) ∨ ∃ β, G.edge H β p)

variable {f} {s L D : M.N} {A : M.R}

theorem Log.chain (h : Log f s L D A) : R5TRSibling.Chain f s L D :=
  ⟨h.1,fun i l => (h.2 i l).1⟩

def Log.record (h : Log f s L D A) (facts : Facts M) : Record f.p := h.chain.record facts

end
end R5TRExtraLog
