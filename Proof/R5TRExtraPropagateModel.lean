import R5TRExtraPropagateNative
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 3600
namespace R5TRExtraPropagate.Native
open R5TRRegistration (Before)
open R5TRLastWord (cutRoot trunk)
open R5TRSplit (owner)
open R5TRMixed (moved)
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Sentence GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRNest R5TRAlignment
open R5UpperKernel (weak_test)
open R5TRPropagate (limit)
open R4Validity (enc)
open TBMS.Native (Expr)
noncomputable section
section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

def Check (x t a c C k j m H q J r : N) :=
  program pr_column R (R.pair x t) = R.S c → program pr_column R (R.pair x a) = R.S C →
  k < limit R c → cell R x t k (R.S (program pr_number R m)) H →
  (program pr_slot R (R.pair x (R.pair t (R.S k))) = R.zero ∨
    cell R x t (R.S k) (R.S q) J ∧ q < program pr_number R a) →
  sees R t m → runs R x (R.S k) m r = R.S a →
  (j = R.S k ∧ ¬ limit R C < R.S k ∨ j = limit R C ∧ limit R C < R.S k) →
  Before R (cutRoot R c (R.S k) (trunk R x t)) (moved R a t (cutRoot R C j (trunk R x a)))
end

theorem checkStd {E : BTBMS.Forest} (v : BTBMS.IsStd E) (t a c C k j m H q J r : ℕ) :
    Check U (encode (enc E)) t a c C k j m H q J r := by
  rw [←encode_ofNat (α:=Addr) t,←encode_ofNat (α:=Addr) a]
  unfold Check cell sees runs limit cutRoot moved owner raiseE sub Before
  rw [R5TRClosed.trunkStd,R5TRClosed.trunkStd]
  simp only [program_std,pair_std,prod_std,zero_std,succ_std,ofNat_encode,ofNat_nat,encode_nat,
    some_iff,none_iff,num_std,encode_injective.eq_iff]
  intro src dst lt old low start path rest
  have h := physical (r:=r) v src dst lt old low start path
  rcases rest with ⟨rfl,u⟩|⟨rfl,u⟩
  · rwa [min_eq_left (le_of_not_gt u)] at h
  rwa [min_eq_right u.le] at h
variable {M : Model} [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred}

theorem model (facts : Facts M) {x t a c C k j m H q J r : M.N} (v : Valid R x) :
    Check R x t a c C k j m H q J r := by
  obtain ⟨b,u,rfl⟩ := v
  let h := Raw.PR.id.left.left.left.left
  have law := (h.rel h weak_test.1).imp (show Raw.PRPred (fun B z =>
    let f := B.left (B.left (B.left z))
    let g := B.right (B.left (B.left z))
    let l := B.right (B.left z)
    let e := B.right z
    Check B (program state_pr B (B.left f)) (B.right f) (B.left (B.left g)) (B.right (B.left g))
      (B.left (B.right g)) (B.right (B.right g)) (B.left (B.left l)) (B.right (B.left l))
      (B.left (B.right l)) (B.right (B.right l)) (B.left e) (B.right e)) from by
        dsimp only
        unfold Check cell sees runs limit Before
        track_pr)
  have test := transfer facts R law (by
    intro y
    simp only [weak_test.exact]
    rintro ⟨E,_,he,_,_⟩
    rw [program_std,ofNat_nat,encode_nat,readState he]
    exact checkStd ((R4Forest.Histories.represented _).mpr ⟨_,he⟩) _ _ _ _ _ _ _ _ _ _ _)
    (R.pair (R.pair (R.pair (R.pair b t) (R.pair (R.pair a c) (R.pair C k)))
      (R.pair (R.pair j m) (R.pair H q))) (R.pair J r))
  simp only [R.left_pair,R.right_pair] at test
  exact test u
end
end R5TRExtraPropagate.Native
