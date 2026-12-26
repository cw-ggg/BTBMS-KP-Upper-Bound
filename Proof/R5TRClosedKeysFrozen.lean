import R5TRClosedKeysPiece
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
open R5TRLastWord (cutRoot)
open R5TRClosedList (Live)
open R5TRReadback (Frozen)
open R5TRNeighbors (label field exactRead)
open R5TRAssembly (Start)
variable {f} {s a i b H j : M.N} {q p x y : M.R} {facts : Facts M} (A : Start f facts)
local notation "freeName" => free G (G.numeral G.zero)

theorem supported (facts : Facts M) (h : Live f q s a i) (j : M.N) :
    Safe R (owner R a) (program pr_number R (addr f s a i)) (raw R (block f s a i) j) := by
  let c := headCol f s a i
  let K := rest f s a i
  have u (t) : Safe R (owner R a) (program pr_number R (addr f s a i)) (raw R (cutRoot R c R.zero K) t) := by
    have g := support facts h.1.1 h.2 t
    dsimp only at g
    rw [pieceEq facts h,←addressNum facts] at g
    exact g
  have d := R5TRSplit.head R facts (headEq facts h)
  unfold block remnant
  by_cases z : R5TRSplit.top R c = R.zero
  · rw [d.2.2.1 z]
    rcases view R j with rfl|⟨k,rfl⟩
    · rw [(R5TRLastWord.measure R facts _ _ _ R.zero).2.2.1]
      exact .inl (by rw [R.s]; exact R.M.lt_next _)
    rw [←((R5TRLastWord.frontAt R facts c R.zero K _ _ k d.1).2.1 z).2]
    exact u _
  rw [(d.2.1 z).1]
  exact u _

theorem zeroName (p : M.R) : G.col (A.D.data p) R.zero = freeName := by
  have h := ((binary_family G (R5TRFibres.allLow A.W f)).choose_spec _ _).mp (A.D.single p).choose_spec.1 R.zero
  rcases h with ⟨⟨_,_,_,_,_,_,_,_,e,_⟩,_⟩|⟨_,e⟩
  · rw [R.z,R.s] at e
    exact ((R.M.zero _).trans_lt (R.M.lt_next _)).ne e |>.elim
  exact e

theorem addr0 : number (ofNat Addr 0) = 0 := by
  rw [show (0 : ℕ) = encode (([],0) : Addr) from rfl, ofNat_encode]; rfl

theorem zeroHost (facts : Facts M) : owner R R.zero = R.S R.zero := by
  apply transfer facts R (P:=fun B _ => owner B B.zero = B.S B.zero) _ _ R.zero
  · exact by track_pr
  intro z; unfold owner; action_std; rw [addr0]

theorem frozenLabel {k o : M.N} (u : ¬ program pr_number R b < o)
    (old : G.col (A.D.data p) o = freeName)
    (d : Safe R o (program pr_number R b) (R.S (R.S k))) :
    label A.D R p b k = label A.D R freeName R.zero (sub R k (program pr_number R b)) := by
  have tr := transfer facts R (P:=fun B z =>
    let o := B.left z
    let b := B.left (B.right z)
    let k := B.right (B.right z)
    ¬program pr_number B b < o → Safe B o (program pr_number B b) (B.S (B.S k)) →
    (k < owner B b ∧ k = o ∧ sub B k (program pr_number B b) = B.zero) ∨
      (¬k < owner B b ∧ ¬sub B k (program pr_number B b) < owner B B.zero ∧
       program Frozen.pr_diff B (B.pair k (owner B b)) = program Frozen.pr_diff B
         (B.pair (sub B k (program pr_number B b)) (owner B B.zero))))
    (by dsimp only; unfold Safe; track_pr) (by
      intro z; unfold Safe owner sub; action_std
      rw [addr0]; omega) (R.pair o (R.pair b k))
  simp only [R.left_pair,R.right_pair] at tr
  unfold label
  rcases tr u d with ⟨l,rfl,e⟩|⟨l,r,e⟩
  · rw [if_pos l,e,zeroHost facts,if_pos (by rw [R.s]; exact R.M.lt_next _),old,zeroName]
  rw [if_neg l,if_neg r,field,field,e]

theorem squashAt (facts : Facts M) (b k : M.N) :
    clearAt R b R.zero = R.zero ∧ clearAt R b (R.S R.zero) = R.S R.zero ∧
      clearAt R b (R.S (R.S k)) = R.S (R.S (sub R k b)) := by
  simpa only [R.left_pair,R.right_pair] using transfer facts R (P:=fun B z =>
    clearAt B (B.left z) B.zero = B.zero ∧ clearAt B (B.left z) (B.S B.zero) = B.S B.zero ∧
      clearAt B (B.left z) (B.S (B.S (B.right z))) = B.S (B.S (sub B (B.right z) (B.left z))))
    (by track_pr) (by intro z; unfold clearAt sub; action_std; exact ⟨rfl,rfl,rfl⟩) (R.pair b k)

theorem normalizedWhole (h : Live f q s a i)
    (old : G.col (A.D.data p) (owner R a) = freeName)
    (d : A.D.Whole R p (addr f s a i) (block f s a i) x) :
    A.D.Whole R freeName R.zero (norm R (program pr_number R (addr f s a i)) (block f s a i)) x := by
  let b := addr f s a i
  let H := block f s a i
  obtain ⟨y,r,_⟩ := A.D.existsWhole R freeName R.zero (norm R (program pr_number R b) H)
  intro j
  rw [←r]
  have e := readNorm (R:=R) facts (program pr_number R b) H j
  have g := supported facts h j
  have t := squashAt (R:=R) facts (program pr_number R b)
  rcases view R (raw R H j) with z|⟨n,z⟩
  · rw [(R5TRNeighbors.closedAt f d).mpr z,(R5TRNeighbors.closedAt f r).mpr (by rw [e,z,(t R.zero).1])]
  rcases view R n with rfl|⟨k,rfl⟩
  · rw [(exactRead f facts d).1 z,(exactRead f facts r).1 (by rw [e,z,(t R.zero).2.1])]
  have l := (headBound facts h).2
  rw [headEq facts h] at l
  rw [z] at g
  rw [(exactRead f facts d).2 _ z,(exactRead f facts r).2 (sub R k (program pr_number R b))
    (by rw [e,z,(t k).2.2]),frozenLabel A l old g]

theorem strictWhole {J : M.N} (d : A.D.Whole R freeName R.zero H x)
    (e : A.D.Whole R freeName R.zero J y) (l : Before R H J) : A.D.Lt x y := by
  obtain ⟨j,p,t⟩ := R5TRNeighbors.discrepancy facts l
  refine ⟨j,?_,R5TRNeighbors.rawStrict f facts d e ?_ t⟩
  · intro k u
    rw [R.less] at u
    rw [d,e]
    unfold Frozen.letter Ground.pack
    dsimp only
    rw [f.p.pack]
    have eq := p k u
    unfold raw at eq
    rw [eq]
  intro _ i b _ _ lt small
  rw [zeroHost facts,R.s,R.z] at small
  exact (lt.not_ge ((R.M.lt_next_iff.mp small).trans (R.M.zero i))).elim
end
end R5TRClosedKeys
