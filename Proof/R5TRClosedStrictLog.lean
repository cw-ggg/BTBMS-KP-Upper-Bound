import R5TRClosedStrictNative
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRClosedStrict
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open R5AdmissibleDomain Primitive R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRAlignment.Frame R5TRRegistration R5TRClock R5TRClosed
open R5TRPrice (pr_halt Above accurate)
open R5TRNest (ans)
open R5UpperKernel (weakIndex weak_test)
open R4Validity (enc)
noncomputable section
section
variable {N : Type} [LinearOrder N] [Zero N] {P : ℕ → N → N → Prop} (B : RawModel P)

def Reach (x a t : N) := program pr_halt B (B.pair (B.pair x a) t) = a

def Test (x a t b j H : N) := Reach B x a t →
    cell B x b j (B.S (program pr_number B t)) H →
    program pr_resolve B (B.pair b (program pr_number B t)) = B.S t →
    Reach B x a b ∧ (ans B x a = B.zero → ans B x b = B.zero → Before B (key B x b) (key B x a))
end

theorem reachStd (x a t : ℕ) : Reach U x a t ↔
    Above (ofNat TBMS.Native.Expr x) (ofNat Addr t) (ofNat Addr a) := by
  rw [Reach,program_std,pair_std,pair_std,prod_std,prod_std,←accurate]
  exact ⟨fun h => by simpa only [ofNat_encode] using congrArg (ofNat Addr) h,
    fun h => by rw [h,encode_ofNat]⟩

theorem standard {E : BTBMS.Forest} (v : BTBMS.IsStd E) (a t b j H : ℕ) :
    Test U (encode (enc E)) a t b j H := by
  simp only [Test,reachStd,cell,ans,ofNat_encode]
  action_std
  simp only [some_iff,prod_std,ofNat_nat]
  intro h e r
  obtain ⟨u,k⟩ := physical v h e r
  refine ⟨u,?_⟩
  intro za zb
  have l := k za zb
  simp only [encode_ofNat] at l
  simp only [program_std,pair_std,prod_std,succ_std,ofNat_encode,ofNat_nat,encode_nat] at l
  exact l

variable {M : Model} [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {x : M.N}

theorem reachRefl (facts : Facts M) (x a : M.N) : Reach R x a a := by
  have g := transfer facts R (P:=fun B z => Reach B (B.left z) (B.right z) (B.right z))
    (by unfold Reach; track_pr) (fun _ => (reachStd _ _ _).mpr .refl) (R.pair x a)
  simpa only [R.left_pair,R.right_pair] using g

theorem rule (facts : Facts M) (v : Valid R x) (a t b j H : M.N) : Test R x a t b j H := by
  obtain ⟨i,u,rfl⟩ := v
  have g := transfer facts R (P:=fun {_} [_] [_] {P} B z =>
    let y := B.right z
    P weakIndex (B.left z) (B.left z) → Test B (program state_pr B (B.left z))
      (B.left (B.left y)) (B.right (B.left y)) (B.left (B.right y))
      (B.left (B.right (B.right y))) (B.right (B.right (B.right y)))) (by
      dsimp only
      refine (Raw.PR.id.left.rel Raw.PR.id.left weak_test.1).imp ?_
      unfold Test Reach cell ans Before
      track_pr) (by
      intro z
      simp only [weakIndex,weak_test.exact]
      rintro ⟨E,_,e,_,_⟩
      rw [program_std,ofNat_nat,encode_nat,readState e]
      exact standard ((R4Forest.Histories.represented _).mpr ⟨_,e⟩) _ _ _ _ _)
    (R.pair i (R.pair (R.pair a t) (R.pair b (R.pair j H))))
  simp only [R.left_pair,R.right_pair] at g
  exact g u

variable {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G} {f : Frame path R}
  {s L D : M.N} {A : M.R}

/-- Internal induction keeps the very first address fixed through the whole log. -/
theorem history (facts : Facts M) (log : Log f s L D A) :
    Reach R (f.p.stateAt s) (R.M.atIndex D 0) (R.M.atIndex D L) := by
  let a := R.M.atIndex D 0
  let p (k : M.N) := k ≤ L → Reach R (f.p.stateAt s) a (R.M.atIndex D k)
  have ad : Geo.Ad R.M p := by
    apply (R.M.idFn.le (R.M.K L)).imp
    have v := (internal R (program_pr pr_halt)).comp
      ((R.M.K (R.pair (f.p.stateAt s) a)).pair ((R.M.K D).idx R.M.idFn))
    apply (v.eq (R.M.K a)).of_eq
    intro k
    rw [←R.p]; rfl
  refine R.M.ind ad (fun _ => reachRefl facts _ _) ?_ L le_rfl
  intro k ih le
  have lt := (R.M.next _ _).mp le
  obtain ⟨c,H,col,cut,res⟩ := (log.2 k lt).1
  have entry := slot_of_column R facts col (program pr_skip R c)
  rw [←(firstLaw R facts c).2.2.2,cut] at entry
  exact (rule facts (f.p.valid s) a _ _ _ _ (ih lt.le) entry res).1
end
end R5TRClosedStrict
