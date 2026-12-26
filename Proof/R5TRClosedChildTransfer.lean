import R5TRClosedChildPhysical
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRClosedChild
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open R5AdmissibleDomain Primitive R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRAlignment.Frame R5TRRegistration R5TRClock R5TRClosed
open R5TRSplit (total owner root pr_lead)
open R5TRLastWord (trunk)
open R5TRNest (ans)
open R5UpperKernel (weakIndex weak_test)
open R4Validity (enc)
noncomputable section

section
variable {N : Type} [LinearOrder N] [Zero N] {P : ℕ → N → N → Prop} (B : RawModel P)

def Test (x a b c : N) := ans B x a = B.zero → ans B x b = B.zero →
    program pr_column B (B.pair x b) = B.S c → program pr_lead B c = owner B a →
    program pr_resolve B (B.pair b (program pr_number B a)) = B.S a →
    Before B (key B x b) (key B x a)
end

theorem standard {E : BTBMS.Forest} (v : BTBMS.IsStd E) (a b c : ℕ) :
    Test U (encode (enc E)) a b c := by
  unfold Test ans owner
  action_std
  simp only [some_iff]
  intro za zb read first res
  have h := physical v za zb read first res
  simp only [encode_ofNat] at h
  simp only [program_std,pair_std,prod_std,succ_std,ofNat_encode,ofNat_nat,encode_nat] at h
  exact h

variable {M : Model} [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {x : M.N}

theorem internal (facts : Facts M) (v : Valid R x) (a b c : M.N) : Test R x a b c := by
  obtain ⟨i,u,rfl⟩ := v
  have t := transfer facts R (P:=fun {_} [_] [_] {P} B z =>
    P weakIndex (B.left z) (B.left z) → Test B (program state_pr B (B.left z))
      (B.left (B.right z)) (B.left (B.right (B.right z))) (B.right (B.right (B.right z)))) (by
      refine (Raw.PR.id.left.rel Raw.PR.id.left weak_test.1).imp ?_
      unfold Test ans Before
      track_pr) (by
      intro z
      simp only [weakIndex,weak_test.exact]
      rintro ⟨E,_,g,_,_⟩
      rw [program_std,ofNat_nat,encode_nat,readState g]
      exact standard ((R4Forest.Histories.represented _).mpr ⟨_,g⟩) _ _ _)
    (R.pair i (R.pair a (R.pair b c)))
  simp only [R.left_pair,R.right_pair] at t
  exact t u

variable {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G} {f : Frame path R}
  {facts : Facts M} {s a b i : M.N}

theorem strict (facts : Facts M) (cl : Closed f s a)
    (rank : i < total R (owner R a) (trunk R (f.p.stateAt s) a)) :
    let H := trunk R (f.p.stateAt s) a
    let b := physicalAddr R a (root R a H i)
    Closed f s b → Before R (key R (f.p.stateAt s) b) (key R (f.p.stateAt s) a) := by
  intro H b c
  obtain ⟨d,g,z⟩ := cl
  obtain ⟨e,h,w⟩ := c
  have u := (R5TRSplit.laws R facts _ _ _ i).1 rank
  obtain ⟨read,r⟩ := physicalRead facts _ _ _ u.1
  exact internal facts (f.p.valid s) a b _ ((R5TRNest.readAns facts g).1 z)
    ((R5TRNest.readAns facts h).1 w) read u.2.1 r

theorem comparison (facts : Facts M) (cl : Closed f s a)
    (rank : i < total R (owner R a) (trunk R (f.p.stateAt s) a)) :
    let H := trunk R (f.p.stateAt s) a
    let b := physicalAddr R a (root R a H i)
    Closed f s b → (pool f).lt (record G s b) (record G s a) := by
  intro H b c
  exact (compareAt f c cl).mpr (strict facts cl rank c)

end
end R5TRClosedChild
