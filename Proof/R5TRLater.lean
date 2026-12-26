import R5TRLaterRead
import R5TRLaterPath
import R5TRLaterProposal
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


open R5TRLastWord
open R5TRSplit (part len width parentAt readCol portion)
open TBMS.Native (Expr)

theorem canonical (f : Frame path R) (w : HasW G) (sch : RealClock.Scheme G) (facts : Facts M) :
    (Start.actual f facts w sch).L = L f (Start.actual f facts w sch).W facts := rfl

/-- In every selected body the first column following the host really exists. -/
theorem nonempty (actual : a.L = L f a.W facts) (v : Chosen G a.P r.mothers q)
    {x : M.R} (hx : (R5TRTerminal.selected G r.mothers q).has x)
    (eq : G.col x G.zero = mother G s b d) :
    let H := levelAt R (f.p.stateAt s) b
    R.S (R.right b) < untilAt R H (R.right b) (parentAt R H (R.right b)) := by
  obtain ⟨i,rfl⟩ := hx.2
  obtain ⟨z,h,_⟩ := total hx.1
  obtain ⟨t,w,_⟩ := total (v.1.1 (G.succ i))
  obtain ⟨j,lt⟩ := (compare actual (v.1.1 _) hx.1 w h).mp (v.1.2 i)
  obtain ⟨s',b',d',e,p⟩ := h
  have e' := congrArg (fun y => G.col y G.zero) e
  simp only [aliasMother,eq] at e'
  obtain ⟨rfl,rfl,rfl⟩ := motherInj e'
  have k := R5TRNeighbors.beforeEnd facts f p lt
  have law := transfer facts R (P:=fun Z z =>
    let H := Z.left z
    let l := Z.left (Z.right z)
    let r := Z.left (Z.right (Z.right z))
    Z.right (Z.right (Z.right z)) < len Z (part Z H l r) → l < r)
    (by dsimp only; track_pr) (by
      intro z
      unfold part len
      action_std
      intro h
      by_contra! n
      rw [portion,List.drop_eq_nil_of_le (by simp; omega)] at h
      change _ < (tapes 0).1.length at h
      rw [tapes_zero] at h
      exact Nat.not_lt_zero _ h)
  let H := levelAt R (f.p.stateAt s) b
  have l := law (R.pair H (R.pair (R.S (R.right b))
    (R.pair (untilAt R H (R.right b) (parentAt R H (R.right b))) j)))
  simp only [R.left_pair,R.right_pair] at l
  exact l k

theorem sibling (facts : Facts M) {x : M.N}
    (k : j < width R (levelAt R x b)) :
    program pr_column R (R.pair x (R.pair (R.left b) j)) = R.S (readCol R (levelAt R x b) j) := by
  have law := transfer facts R (P:=fun Z z =>
    let x := Z.left z
    let b := Z.left (Z.right z)
    let j := Z.right (Z.right z)
    j < width Z (levelAt Z x b) → program pr_column Z (Z.pair x (Z.pair (Z.left b) j)) =
      Z.S (readCol Z (levelAt Z x b) j))
    (by dsimp only; track_pr) (by
      intro z
      unfold width levelAt readCol
      action_std
      rw [unpair (α:=Route) (β:=ℕ)]
      simp only [R5TRTrack.column]
      cases inside _ _ with
      | none => exact fun h => (Nat.not_lt_zero _ h).elim
      | some H =>
        simp only [Option.getD_some,Option.bind_some]
        intro l
        rw [List.getElem?_eq_getElem l]; rfl)
    (R.pair x (R.pair b j))
  simp only [R.left_pair,R.right_pair] at law
  exact law k

/-- Every actual top-level column of the selected body is located in the
source forest. If it returns directly to the selected record, no alias of
this occurrence can come from the initial write, any later write, or this pool. -/
theorem selectedBody (actual : a.L = L f a.W facts) (v : Chosen G a.P r.mothers q)
    {x : M.R} (hx : (R5TRTerminal.selected G r.mothers q).has x)
    (eq : G.col x G.zero = mother G s b d) :
    let H := levelAt R (f.p.stateAt s) b
    let l := R.S (R.right b)
    let t := untilAt R H (R.right b) (parentAt R H (R.right b))
    l < t ∧ ∀ j, l ≤ j → j < t →
      let u := R.pair (R.left b) j
      program pr_column R (R.pair (f.p.stateAt s) u) = R.S (readCol R H j) ∧
      (Link R (f.p.stateAt s) u b → ∀ e, ¬ Written G (axis a.W) a.F (mother G s u e) ∧
        ∀ k, ¬ ((Request.pool a).row q).has (name G s u k e)) := by
  refine ⟨nonempty actual v hx eq,?_⟩
  intro j _ lt
  obtain ⟨_,_,_,e,p⟩ := R5TRBooks.source f ((domainAt _ _ _ _).mp (r.sound.source _ hx.1.1.1)).1
  have y := congrArg (fun a => G.col a G.zero) e
  simp only [aliasMother,eq] at y
  obtain ⟨rfl,rfl,rfl⟩ := motherInj y
  have inside := (located R facts p).1
  have bound := (fenceAt R facts _ _ (parentAt R (levelAt R (f.p.stateAt s) b) (R.right b)) j inside).2.1
  refine ⟨sibling facts (lt.trans_le (le_of_not_gt bound)),fun link e => ?_⟩
  exact ⟨noOld hx.1 eq link (R.left_pair _ _).symm,fun _ => noAlias a link (R.left_pair _ _).symm⟩

/-- The proposed test separates the omitted part from the actual pool
on every selected mother, with the same token and unchanged source log. -/
theorem proposedCase (actual : a.L = L f a.W facts) (v : Chosen G a.P r.mothers q)
    {x : M.R} (hx : (R5TRTerminal.selected G r.mothers q).has x)
    (eq : G.col x G.zero = mother G s b d) :
    ∃ tok, G.edge (tokens a.W a.F) (allSlots G q) tok ∧
      let H := levelAt R (f.p.stateAt s) b
      let t := untilAt R H (R.right b) (parentAt R H (R.right b))
      ∀ j, R.right b < j → j < t →
        let u := R.pair (R.left b) j
        let α := G.pair (allSlots G q) tok
        Link R (f.p.stateAt s) u b →
          (Proposal.Extra f s b u d α ∧ ¬ Sent f s b u d α) ∧
          ∀ e k, ¬ ((Request.pool a).row q).has (name G s u k e) := by
  obtain ⟨tok,sign,_⟩ := r.token v
  refine ⟨tok,sign,?_⟩
  dsimp only
  intro j l t link
  have atJ := (selectedBody actual v hx eq).2 j (by rw [R.s]; exact (R.M.next _ _).mpr l) t
  obtain ⟨i,y⟩ := hx.2
  have h := (congrArg (fun z => G.col z G.zero) y).trans eq
  exact ⟨Proposal.additional facts h (R.left_pair _ _).symm (by rw [R.right_pair]; exact l)
    (by dsimp only; rw [R.right_pair]; exact t) link,fun e => (atJ.2 link e).2⟩
end
end R5TRLater
