import R5TRClosedKeysTape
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
variable {f} {s a i t b : M.N}

include f in
theorem digitAt (facts : Facts M) (s a i j : M.N) :
    let x := f.p.stateAt s
    let H := trunk R x a
    raw R (digit R x a i) j = clearAt R (add R (owner R a) (root R a H i)) (raw R (piece R a H i) j) := by
  dsimp only [digit,child]
  rw [readNorm facts]
  exact congrArg (fun d => clearAt R d _) (addressNum facts a _)

theorem relative (facts : Facts M) (cl : Closed f s a)
    (rank : i < count R a (trunk R (f.p.stateAt s) a)) (j : M.N) :
    let x := f.p.stateAt s
    let l := root R a (trunk R x a) i
    Safe R (R.S R.zero) (R.S l) (raw R (orig R x a i) j) ∧
    raw R (digit R x a i) j = clearAt R (R.S l) (raw R (orig R x a i) j) := by
  intro x l
  rw [digitAt (f:=f) facts,orig,readNorm facts]
  have tr := transfer facts R (P:=fun B z =>
    let a := B.left z
    let l := B.left (B.right z)
    let n := B.right (B.right z)
    Safe B (B.S a) (add B (B.S a) l) n →
    Safe B (B.S B.zero) (B.S l) (clearAt B a n) ∧
      clearAt B (add B (B.S a) l) n = clearAt B (B.S l) (clearAt B a n))
    (by dsimp only; unfold Safe; track_pr) (by
      intro z
      unfold Safe add clearAt
      action_std
      simp only [squash_eq]; omega)
    (R.pair (program pr_number R a) (R.pair l (raw R (piece R a (trunk R x a) i) j)))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr (support facts cl rank j)

theorem aligned (facts : Facts M) (ca : Closed f s a) (cb : Closed f t b)
    (p : i < count R a (trunk R (f.p.stateAt s) a)) (q : i < count R b (trunk R (f.p.stateAt t) b))
    (eq : root R a (trunk R (f.p.stateAt s) a) i = root R b (trunk R (f.p.stateAt t) b) i) :
    let x := f.p.stateAt s
    let y := f.p.stateAt t
    (orig R x a i = orig R y b i → digit R x a i = digit R y b i) ∧
    (Before R (orig R x a i) (orig R y b i) → Before R (digit R x a i) (digit R y b i)) := by
  dsimp only
  have u := relative facts ca p
  have v := relative facts cb q
  have same (j) (e : raw R (orig R (f.p.stateAt s) a i) j = raw R (orig R (f.p.stateAt t) b i) j) :
      raw R (digit R (f.p.stateAt s) a i) j = raw R (digit R (f.p.stateAt t) b i) j := by
    rw [(u j).2,(v j).2,eq,e]
  constructor
  · exact fun h => eqOfRaw facts (fun j => same j (by rw [h]))
  intro h
  obtain ⟨j,w,l⟩ := R5TRNeighbors.discrepancy facts h
  apply beforeOfDiff facts j (fun k d => same k (w k d))
  rw [(u j).2,(v j).2,eq]
  exact strictly facts (by rw [←eq]; exact (u j).1) (v j).1 l
end
end R5TRClosedKeys
