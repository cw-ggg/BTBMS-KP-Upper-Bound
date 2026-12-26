import R5TRAssemblyPlan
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
open OneY.PairPTO.Calibration R5TRTrack R5WCode Encodable Denumerable
open R5TRTerminal (pr_cursor before_cursor at_cursor)

theorem zeroNat (l : List TBMS.Native.Entry) : R5TRTerminal.cursor 1 l = zeros l := by
  induction l with
  | nil => rfl
  | cons e t h =>
    have b : R5TRRank.grade e.2 < 1 ↔ e.2 = .nil := by
      rw [R5TRRank.grade]; split <;> simp_all
    change (if R5TRRank.grade e.2 < 1 then R5TRTerminal.cursor 1 t + 1 else 0) =
      (if e.2 = .nil then zeros t + 1 else 0)
    simp only [b,h]

def endAt (f : Frame path R) (n : ℕ) (x : M.R) := R5TRTerminal.pos R (col f x) (grade G n)

theorem endZero (facts : Facts M) (x : M.R) : endAt f 0 x = limit R (col f x) := by
  have h := transfer facts R (((program_pr pr_cursor).comp (Raw.PR.id.pair Raw.PR.zero.succ)).eq
    (program_pr pr_zeros)) (by
      intro i
      track_std
      exact zeroNat _) (col f x)
  change R5TRTerminal.pos R _ (G.ar.raw.S G.ar.raw.zero) = _
  rw [f.p.succ,f.p.zero]
  exact h

theorem slotBelow (facts : Facts M) {i c g : M.N} (h : i < R5TRTerminal.pos R c g) :
    ∃ k H, R5TRPropagate.entry R c i = R.S (R.pair k H) := by
  let v := Raw.PR.id.left
  let read := (program_pr pr_rAt).comp (((program_pr pr_entries).comp v.left.left).pair v.right)
  have law := (v.right.lt ((program_pr pr_cursor).comp v.left)).imp (read.eq Raw.PR.id.right.succ)
  obtain ⟨q,t⟩ := transferEx facts R law (by
    intro z
    let l := (ofNat TBMS.Native.Column (U.left (U.left z))).entries
    let n := U.right (U.left z)
    have bound : R5TRTerminal.cursor n l ≤ l.length := by
      rcases (R5TRTerminal.cursor_spec n l).1 with e|⟨e,y,_⟩
      · exact e.le
      exact (List.getElem?_eq_some_iff.mp y).choose.le
    by_cases b : U.right z < R5TRTerminal.cursor n l
    · refine ⟨encode (l[U.right z]'(b.trans_le bound)),?_⟩
      track_std
      simp only [lPair,rPair,some_iff,ofNat_encode]
      exact fun _ => List.getElem?_eq_getElem (b.trans_le bound)
    refine ⟨0,?_⟩
    track_std
    simp only [lPair,unpair (α:=TBMS.Native.Column) (β:=ℕ),ofNat_nat]
    exact fun l => (b l).elim) (R.pair (R.pair c g) i)
  simp only [R.left_pair,R.right_pair] at t
  exact ⟨R.left q,R.right q,by rw [R.pair_unpair]; exact t h⟩

theorem nextEnd (facts : Facts M) (n : ℕ) (x : M.R) : endAt f n x ≤ endAt f (n+1) x := by
  by_contra! b
  obtain ⟨k,H,e⟩ := slotBelow facts b
  have p := before_cursor facts b e
  rcases at_cursor (R:=R) facts (col f x) (grade G (n+1)) with eq|⟨u,J,y,t⟩
  · unfold endAt R5TRPropagate.entry at e
    rw [eq,R5TRTerminal.end_read facts,←f.p.zero,←f.p.succ] at e
    exact G.ar.succ_ne _ e.symm
  have g := congrArg R.right (R.succ_injective (e.symm.trans y))
  rw [R.right_pair,R.right_pair] at g
  rw [←g] at t
  have z := G.ar.lt_succ (grade G n)
  rw [R.less] at z
  exact t (p.trans z)

end
end R5TRCursor
