import R5TRPhysicalCoverWord
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3200
namespace R5TRPhysicalCover
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks R5TRNest
open scoped R5WCode
noncomputable section
variable {M : Model} {G : Ground M} {W : Window G} {F : M.F}
variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} {f : Frame path R} (facts : Facts M)
open R5TRLastWord (cutRoot measure close start earlier)
open R5TRSplit (raw owner)
open OneY.PairPTO OneY.PairPTO.Calibration Encodable Denumerable
open GapStudy.ThreeSort.Arithmetic OmegaY.PTO.Sentence
variable {D : Frozen G} {i j k a d H J : M.N} {p u v : M.R}

/-- Direct numerical check on a tape atom. -/
def Move (R : RawModel M.pred) (a d x y : M.N) :=
  (x = R.zero → y = R.zero) ∧ (x = R.S R.zero → y = R.S R.zero) ∧
  ∀ k, x = R.S (R.S k) → y = R.S (R.S (R5TRTrack.shift R (owner R a) d k))

include f facts in
theorem high (h : D.Whole R p a H u) (e : raw R H i = R.S (R.S k))
    (t : ¬k < owner R a) : G.col u i = embed G (embed G (embed G
      (G.numeral (program Frozen.pr_diff R (R.pair k (owner R a)))))) := by
  have diff : program Frozen.pr_diff R (R.pair (R.S (R.S k)) (R.S (R.S R.zero))) = k :=
    transfer facts R (P:=fun B z => program Frozen.pr_diff B
      (B.pair (B.S (B.S z)) (B.S (B.S B.zero))) = z) (by track_pr) (by intro z; action_std; omega) k
  have ne (n) : R.S n ≠ R.zero := by
    rw [R.z,R.s]; exact ((R.M.zero _).trans_lt (R.M.lt_next _)).ne'
  rw [h]
  unfold Frozen.letter Ground.one Ground.pack Ground.succ Ground.zero
  dsimp only
  unfold raw at e
  rw [f.p.pack,f.p.succ,f.p.zero,e,if_neg (ne _),if_neg (fun q => ne _ (R.succ_injective q)),diff,
    R.less,if_neg t]

include f facts in
theorem move (u' : D.Whole R p a H u) (v' : D.Whole R p a J v)
    (h : Move R a d (raw R H i) (raw R J j)) :
    R5TRPrice.shift G R d (G.col u i) (G.col v j) := by
  rcases R5TRTrack.view R (raw R H i) with e|⟨n,e⟩
  · rw [close f u' e,close f v' (h.1 e)]
    exact .inl ⟨_,rfl,rfl⟩
  rcases R5TRTrack.view R n with rfl|⟨k,rfl⟩
  · rw [start f u' e,start f v' (h.2.1 e)]
    exact .inr ⟨_,_,rfl,rfl,.inl ⟨_,rfl,rfl⟩⟩
  have out := h.2.2 _ e
  by_cases lt : k < owner R a
  · rw [(rebase R facts (owner R a) d k k k k).1 lt] at out
    rw [earlier f facts u' e lt,earlier f facts v' out lt]
    exact .inr ⟨_,_,rfl,rfl,.inr ⟨_,_,rfl,rfl,.inl ⟨_,rfl,rfl⟩⟩⟩
  rw [(rebase R facts (owner R a) d k k k k).2.1 lt] at out
  have law := transfer facts R (P:=fun S z =>
      let x := S.left z
      let y := S.left (S.right z)
      let n := S.right (S.right z)
      ¬x < y → ¬add S x n < y ∧
        add S n (program Frozen.pr_diff S (S.pair x y)) = program Frozen.pr_diff S (S.pair (add S x n) y))
    (by dsimp only; track_pr) (by intro z; unfold add; action_std; omega)
    (R.pair k (R.pair (owner R a) d))
  simp only [R.left_pair,R.right_pair] at law
  rw [high (f:=f) facts u' e lt,high (f:=f) facts v' out (law lt).1,←(law lt).2]
  exact .inr ⟨_,_,rfl,rfl,.inr ⟨_,_,rfl,rfl,.inr ⟨_,_,rfl,rfl,_,rfl,rfl⟩⟩⟩

/-- Each phase keeps the sender's root and original cursor. In the
literal cap the sender is on the closing route, with no following body. -/
def phase (R : RawModel M.pred) (K a j n : M.N) :=
  let T := R5TRTrack.sub R (exec R R.zero K n) (R.S R.zero)
  let C := R5TRTrack.sub R (program pr_column R (R.pair T a)) (R.S R.zero)
  cutRoot R C j R.zero

include f in
theorem phaseLow {X : Type} {Γ : Ctx M X} {t : X → M.N} (K a j : M.N) (h : Local.Num Γ t) :
    Local.Num Γ (fun i => phase R K a j (t i)) := by
  have out := appLow (R:=R) (program_pr (R5KProgram.pr_run R5KProgram.pr_splice))
    ((Local.Num.const (R.pair R.zero K)).pair G h)
  have tree := appLow (R:=R) (program_pr pr_sub) (out.pair G (Local.Num.const (R.S R.zero)))
  have row := appLow (R:=R) (program_pr pr_column) (tree.pair G (Local.Num.const a))
  have code := appLow (R:=R) (program_pr pr_sub) (row.pair G (Local.Num.const (R.S R.zero)))
  have all := appLow (R:=R) (program_pr R5TRLastWord.pr_spliceRoot)
    (code.pair G (Local.Num.const (R.pair j R.zero)))
  unfold Ground.pack at all
  rw [f.p.pack] at all
  exact all

include f in
theorem series (D : Frozen G) (p : M.R) (K a j : M.N) :
    ∃ z, ∀ i, D.Whole R p a (phase R K a j i) (G.col z i) := by
  let tape i := (D.existsWhole R p a (phase R K a j i)).choose
  have one i := (D.existsWhole R p a (phase R K a j i)).choose_spec
  have low : Numeric M tape := by
    intro Y Δ i h
    constructor
    intro Z Θ π k t e
    refine (D.wholeLow R (Real.const p) (Local.Num.const a)
      (phaseLow (f:=f) K a j (h.comp k)) (real e)).congr fun w => ?_
    exact ⟨fun g => ((one _).2 _ g).symm,fun g => g ▸ (one _).1⟩
  obtain ⟨z,eq⟩ := G.of_bits (P:=fun i l => M.lower l (tape i)) (fun i l => (num l).mem (low (num i)))
  have atZ i : G.col z i = tape i := M.real_ext (eq i)
  exact ⟨z,fun i => by rw [atZ]; exact (one i).1⟩
end
end R5TRPhysicalCover
