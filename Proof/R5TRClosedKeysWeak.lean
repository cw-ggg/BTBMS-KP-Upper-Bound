import R5TRClosedKeysAligned
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRClosedKeys
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open R5AdmissibleDomain Primitive R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRAlignment.Frame R5TRRegistration R5TRClock
open R5TRSplit (startAt total part)
open R5TRLastWord (trunk)
open R5UpperKernel (weakIndex weak_test)
open R4Validity (enc)
open TBMS.Native (Expr ExprLt)
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {X : Type} {Γ : Ctx M X}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {m : ℕ} {path : R5TRClock.Path m G}
  (f : Frame path R)
open R5TRClosed (pr_norm physicalAddr record firstPool pool)
open R5TRSplit (owner root body piece count raw)
open R5TRNeighbors (shifted pivot copy)
variable {f} {s a i l r H : M.N}

theorem copied (facts : Facts M) (h : l ≤ r) (j : M.N)
    (d : Safe R (owner R a) (add R (owner R a) l) (raw R H j)) :
    Safe R (owner R a) (add R (owner R a) r) (raw R (copy R a l r H) j) ∧
    clearAt R (add R (owner R a) l) (raw R H j) =
      clearAt R (add R (owner R a) r) (raw R (copy R a l r H) j) := by
  have tr := transfer facts R (P:=fun B z =>
    let a := B.left (B.left z)
    let l := B.left (B.right (B.left z))
    let r := B.right (B.right (B.left z))
    let H := B.left (B.right z)
    let j := B.right (B.right z)
    ¬r < l → Safe B (owner B a) (add B (owner B a) l) (raw B H j) →
    Safe B (owner B a) (add B (owner B a) r) (raw B (copy B a l r H) j) ∧
    clearAt B (add B (owner B a) l) (raw B H j) =
      clearAt B (add B (owner B a) r) (raw B (copy B a l r H) j))
    (by dsimp only; unfold Safe; track_pr) (by
      intro z
      unfold Safe clearAt raw copy pivot raiseE owner add sub
      action_std
      rw [(R5TRNeighbors.mapped ..).1,List.getElem?_map]
      generalize (R5TRReadback.tapes _).1[(_ : ℕ)]? = o
      match o with
      | none | some 0 | some 1 => simp [squash,R5TRNeighbors.raised]
      | some (k+2) =>
        simp only [Option.map_some,Option.getD_some,R5TRNeighbors.raised,squash,TBMSY.BTBMS.NER.bump]
        split <;> omega) (R.pair (R.pair a (R.pair l r)) (R.pair H j))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr (not_lt.mpr h) d

theorem weak (facts : Facts M) (cl : Closed f s a)
    (rank : R.S i < count R a (trunk R (f.p.stateAt s) a)) :
    ¬ Before R (digit R (f.p.stateAt s) a i) (digit R (f.p.stateAt s) a (R.S i)) := by
  let H := trunk R (f.p.stateAt s) a
  have step : i < R.S i := by rw [R.s]; exact R.M.lt_next _
  have low := step.trans rank
  have le : root R a H i ≤ root R a H (R.S i) :=
    (((R5TRSplit.laws R facts _ _ _ _).1 low).2.2 step).le
  have u (j) := copied facts le j (support facts cl low j)
  have p := (transferTest facts cl i R.zero R.zero).2 rank
  have same (j) (w : raw R (piece R a H (R.S i)) j = raw R (shifted R a H i) j) :
      raw R (digit R (f.p.stateAt s) a (R.S i)) j = raw R (digit R (f.p.stateAt s) a i) j := by
    rw [digitAt (f:=f) facts,digitAt (f:=f) facts,(u j).2,w]
  intro d
  rcases ((laws R facts (shifted R a H i) (piece R a H (R.S i)) i).2.2.resolve_left p) with eq|lt
  · have e := eqOfRaw facts (fun j => same j (by rw [eq]))
    rw [e] at d; exact (laws R facts _ i i).1 d
  obtain ⟨j,r,l⟩ := R5TRNeighbors.discrepancy facts lt
  apply (laws R facts _ i i).1
  refine (laws R facts _ _ _).2.1 d (beforeOfDiff facts j (fun k h => same k (r k h)) ?_)
  rw [digitAt (f:=f) facts,digitAt (f:=f) facts,(u j).2]
  exact strictly facts (support facts cl rank j) (u j).1 l
end
end R5TRClosedKeys
