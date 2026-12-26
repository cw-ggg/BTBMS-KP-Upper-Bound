import R5TRBooks
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace R5TRBooks
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback
noncomputable section
open R5TRPropagate R5WCode R5TRFibres
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {G : Ground M} (W : Window G) (F : M.F)
variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} (f : Frame path R) (facts : Facts M) {X : Type} {Γ : Ctx M X}
variable (H : M.F)

def inFinal (p : M.R) := ∃ j, G.edge (selected W H) (last G) (G.pair p (G.numeral j))

omit [LinearOrder M.N] [Zero M.N] in
theorem finalLow : Unary (M:=M) (inFinal W H) := fun p => exN fun _ r _ j =>
  (Real.const (last G)).edge G ((real (r.real p)).pair G ((num j).numeral G)) (Term.const _)

def mothers := (unary_family G.low (finalLow W H)).choose

omit [LinearOrder M.N] [Zero M.N] in
theorem mothersAt (p : M.R) : M.upper p (mothers W H) ↔ inFinal W H p :=
  (unary_family G.low (finalLow W H)).choose_spec _

variable {W F f H} {L C' : M.F} {P : Axis M} {q tok : M.R}
local notation "C" => compare W f L

theorem sub (h : Chart G (cells W) (Rule W F f C' P) H) (p : M.R)
    (v : M.upper p (mothers W H)) : Written G (axis W) F p := by
  obtain ⟨j,u⟩ := (mothersAt W H p).mp v
  have k := ((domainAt W F f _).mp (selectedBefore h (endHere G) u).1).2
  rwa [(sides G _ _).1] at k

theorem toWritten (h : Chart G (cells W) (Rule W F f C' P) H) {D : Frozen G}
    (r : Presentation (D.rows f 0 (mothers W H)) q) :
    Presentation (T f D (axisPaid W) F 0) q := by
  refine ⟨?_,r.2⟩
  intro i
  obtain ⟨p,j,x,u,v⟩ := r.1 i
  exact ⟨p,j,x,⟨(written_iff G (axisPaid W) F p).mpr (sub h p u.1),u.2⟩,v⟩

theorem selectedFamily (h : Chart G (cells W) (Rule W F f C' P) H) {D : Frozen G}
    (r : Presentation (D.rows f 0 (mothers W H)) q) (s : M.R) (hs : (old G).has s) :
    Family W H s q := by
  intro i
  obtain ⟨p,k,y,v,e⟩ := r.1 i
  obtain ⟨j,l⟩ := (mothersAt W H p).mp v.1
  refine ⟨G.pair p (G.numeral j),?_,?_⟩
  · rw [Register.mom,e,(Rows.fields _ _ _).2,(sides G _ _).1]
  rcases R5TRPropagate.view G hs with rfl|⟨n,b,rfl⟩
  · exact (selectedAt W H _ _).mp l
  exact (selectedBefore h (endHere G) l).2 _ hs (prior G n b)

/-- The first-grade selected interface has no mother eligibility premise.
All presentations share exactly one last selection and preselection. -/
theorem selectedCuts (w : HasW G) (c : Chart G (axis W) (Update f) F)
    (h : Chart G (cells W) (Rule W F f C P) H) (p : Price W F f P) (tails : Terminal W f L)
    (e : Nest W H f) (r : Presentation ((frozen W f facts).rows f 0 (mothers W H)) q)
    (t : G.edge (tokens W F) q tok) (one : One W F f L H P (G.pair q tok)) :
    ∃ B, Cuts W F f facts B q tok (relation f C (event G G.zero false))
      (live W F f H w) (relation f C (last G)) ∧
      ∀ x, M.upper x (mothers W H) ↔ ∃ j, G.edge B.selected (last G) (G.pair x (G.numeral j)) :=
  ⟨_,cuts facts w c h p tails e t (toWritten h r)
    (fun k u _ _ => selectedFamily h r _ (here G k u)) one,mothersAt W H⟩

/-- Empty selection is possible exactly when every full fibre is good. -/
theorem nonempty (w : HasW G) (h : Chart G (cells W) (Rule W F f C' P) H)
    (p : Price W F f P) {s : M.R} (hs : (old G).has s) :
    (∃ x, G.edge (selected W H) s x) ↔ ∃ b, (names W).has b ∧ Bad G (Row W F f C' H s b) := by
  constructor
  · rintro ⟨x,v⟩
    obtain ⟨b,e,r⟩ := (selectedAt W H s x).mp v
    obtain ⟨_,u,y,_⟩ := (read h hs e x).mp r
    exact ⟨b,e,u,y.1⟩
  rintro ⟨b,e,v⟩
  let A := input W F f C' w
  have low : Unary (M:=M) (fun d => Bad G (Row W F f C' H s d)) := by
    intro _ _ _ d
    refine exR ?_
    intro _ _ _ r _ u
    simp only [←readInput W F f w C']
    refine ((Real.const s).pair G (real (r.real d))).use
      (P:=fun _ y => Stream G (A.pool H y).has (A.pool H y).lt _) ?_
    exact fun _ k _ t => A.stream G (Term.const _) t (k.real u)
  obtain ⟨Y,z⟩ := unary_family G.low (P:=fun d => Bad G (Row W F f C' H s d)) low
  obtain ⟨a,t,o,m'⟩ := (namesPaid W).wf Y ⟨b,e,(z _).mpr v⟩
  have g : (Row W F f C' H s a).Defined := by
    rw [←readInput W F f w C']; exact A.defined _ _
  obtain ⟨u,y,_⟩ := chooseBad G P _ p.paid g (fun _ r => p.support _ r.1.1) ((z a).mp o)
  have first : FirstPool W F f C' H s a := fun _ l d r => m' _ l d ((z _).mpr r)
  exact ⟨G.col u G.zero,(selectedAt W H _ _).mpr ⟨_,t,(read h hs t _).mpr
    ⟨.inr first,u,y,G.zero,rfl⟩⟩⟩

theorem finalNonempty (w : HasW G) (h : Chart G (cells W) (Rule W F f C' P) H)
    (p : Price W F f P) : (∃ x, M.upper x (mothers W H)) ↔
      ∃ b, (names W).has b ∧ Bad G (Row W F f C' H (last G) b) := by
  rw [←nonempty w h p (endHere G)]
  constructor
  · rintro ⟨x,y⟩
    obtain ⟨_,z⟩ := (mothersAt W H x).mp y
    exact ⟨_,z⟩
  rintro ⟨x,y⟩
  obtain ⟨_,_,_,_,rfl,_⟩ := ((domainAt W F f x).mp (selectedBefore h (endHere G) y).1).1
  exact ⟨_,(mothersAt W H _).mpr ⟨_,y⟩⟩

end
end R5TRBooks
