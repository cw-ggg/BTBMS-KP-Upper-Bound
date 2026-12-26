import R5TRLaterRange
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
namespace R5TRLater
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open R5AdmissibleDomain Primitive R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks R5TRAssembly
open R5TRAssembly.Request (allSlots)
open R5WCode Encodable Denumerable
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {facts : Facts M} {a : Start f facts} {r : Span a} {q tok d e : M.R} {s b u j : M.N}

namespace Proposal

/- Terminal signatures are disjoint from every ordinary presentation,
independently of how the slot words are represented. -/
omit [LinearOrder M.N] [Zero M.N] in
theorem distinct (T : Rows G) (q : M.R) : ¬ Presentation T (allSlots G q) := by
  intro h
  let i := G.pack G.zero G.zero
  let j := G.pack G.zero G.one
  have diff : i ≠ j := fun eq => G.ar.succ_ne _ (OmegaY.PTO.Gap.SetTree.pair_inj G.ar eq).2.symm
  have eq : Rows.mother G (G.col (allSlots G q) i) = Rows.mother G (G.col (allSlots G q) j) := by
    rw [Request.motherAt,Request.motherAt]
    simp only [i,j,Ground.pack,G.ar.raw.left_pair]
  rcases Words.triN G i j with l|l|l
  · exact h.2 _ _ l eq
  · exact diff l
  exact h.2 _ _ l eq.symm

variable (f : Frame path R)

/-- Candidate additional test, leaving the original registration untouched. -/
def Extra (s b u : M.N) (d α : M.R) :=
  ∃ q tok i, α = G.pair (allSlots G q) tok ∧ G.col (G.col q i) G.zero = mother G s b d ∧
    let H := R5TRLastWord.levelAt R (f.p.stateAt s) b
    let t := R5TRLastWord.untilAt R H (R.right b) (R5TRSplit.parentAt R H (R.right b))
    R.left u = R.left b ∧ R.right b < R.right u ∧ R.right u < t ∧ Link R (f.p.stateAt s) u b

variable {X : Type} {Γ : Ctx M X}
theorem extraLow {s b u : X → M.N} {d α : X → M.R} (t : Local.Num Γ s) (v : Local.Num Γ b)
    (z : Local.Num Γ u) (g : Real Γ d) (y : Real Γ α) :
    Simple Γ (fun w => Extra f (s w) (b w) (u w) (d w) (α w)) := by
  refine exR ?_
  intro _ _ _ k _ q
  refine exR ?_
  intro _ _ _ h _ tok
  refine exN ?_
  intro _ _ _ l _ i
  have p := h.trans l
  have e := k.trans p
  have Q := real (p.real q)
  have S := t.comp e
  have B := v.comp e
  have U' := z.comp e
  have H := appLow (R:=R) (program_pr R5TRLastWord.pr_level) ((f.stateLow S).pair G B)
  have r := appLow (R:=R) Raw.PR.id.right B
  have m := appLow (R:=R) (program_pr R5TRSplit.pr_lead)
    (appLow (R:=R) (program_pr pr_source) (H.pair G r))
  have a := appLow (R:=R) (program_pr R5TRLastWord.pr_boundary) (H.pair G (r.pair G m))
  have j := appLow (R:=R) Raw.PR.id.right U'
  have w := (r.lt j).and ((j.lt a).and (R5TRReadback.linkLow f S U' B))
  simp only [Ground.pack,f.p.pack,R.less] at w
  exact ((y.comp e).eq ((Request.low G Q).pair G (real (l.real tok)))).and
    (((G.col_def (G.col_def Q (num i)) (Local.Num.const _)).eq (motherLow G S B (g.comp e))).and
    (((appLow (R:=R) Raw.PR.id.left U').eq (appLow (R:=R) Raw.PR.id.left B)).and w))

variable {f}
theorem ordinary {T : Rows G} (h : Presentation T q) :
    (Sent f s b u d (G.pair q tok) ∨ Extra f s b u d (G.pair q tok)) ↔
      Sent f s b u d (G.pair q tok) := by
  refine or_iff_left ?_
  rintro ⟨w,_,_,e,_⟩
  obtain rfl := (G.pair_eq e).1
  exact distinct T w h

theorem additional (facts : Facts M) {i : M.N} (mom : G.col (G.col q i) G.zero = mother G s b d)
    (same : R.left b = R.left u) (lt : R.right b < R.right u)
    (bound : let H := R5TRLastWord.levelAt R (f.p.stateAt s) b
             R.right u < R5TRLastWord.untilAt R H (R.right b) (R5TRSplit.parentAt R H (R.right b)))
    (link : Link R (f.p.stateAt s) u b) :
    Extra f s b u d (G.pair (allSlots G q) tok) ∧ ¬ Sent f s b u d (G.pair (allSlots G q) tok) := by
  refine ⟨⟨q,tok,i,rfl,mom,same.symm,lt,bound,link⟩,?_⟩
  intro h
  obtain ⟨_,_,_,_,_,v⟩ := Request.sent.mp h
  exact outside facts same v
end Proposal
end
end R5TRLater
