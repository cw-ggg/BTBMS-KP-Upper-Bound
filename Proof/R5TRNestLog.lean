import R5TRNestTransfer
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 3000
namespace R5TRNest
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Sentence GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRRegistration
open Primrec (fst snd const)
open R4Validity (enc)
open TBMS.Native (Expr)
noncomputable section
variable {M : Model} [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred}

theorem readAns (facts : Facts M) {x a c : M.N}
    (u : program pr_column R (R.pair x a) = R.S c) :
    (program pr_cut R c = R.zero → ans R x a = R.zero) ∧
    ∀ k H, program pr_first R (program pr_cut R c) = R.S (R.pair k H) →
      ans R x a = R.S k := by
  have g (k H) := transfer facts R (P:=fun B z =>
    let y := B.left z
    let b := B.left (B.right z)
    let e := B.right (B.right z)
    program pr_column B y = B.S b →
      (program pr_cut B b = B.zero → program pr_answer B y = B.zero) ∧
      (program pr_first B (program pr_cut B b) = B.S e → program pr_answer B y = B.S (B.left e)))
    (by dsimp only; track_pr) (by
      intro z
      dsimp only
      track_std
      rw [unpair (α:=Expr) (β:=Addr)]
      simp only [some_iff]
      intro h
      rw [answer,h,Option.bind_some]
      constructor
      · intro p
        have eq := encode_injective (a₁:=cut (ofNat TBMS.Native.Column (U.left (U.right z))))
          (a₂:=[]) p
        rw [eq]; rfl
      intro e
      rw [e,unpair (α:=ℕ) (β:=Expr),ofNat_nat,Option.map_some])
    (R.pair (R.pair x a) (R.pair c (R.pair k H)))
  simp only [R.left_pair,R.right_pair] at g
  exact ⟨(g R.zero R.zero u).1,fun k H => (g k H u).2⟩

variable {G : Local.Ground M} {m : ℕ} {path : R5TRClock.Path m G} {f : Frame path R}

theorem locate (facts : Facts M) {s L D j k H : M.N} {A : M.R} (l : Log f s L D A)
    (v : f.At s (R.M.atIndex D L) (R.S j) k H) :
    ∃ i, i < L ∧ k = R.S (program pr_number R (R.M.atIndex D i)) ∧
      program pr_resolve R (R.pair (R.M.atIndex D L) (program pr_number R (R.M.atIndex D i))) =
        R.S (R.M.atIndex D i) := by
  obtain ⟨i,u⟩ := witness facts (f.p.valid s) D L j k H
  unfold Test LinkAt seekAt idAt node at u
  simp only [R.get] at u
  obtain ⟨c,t,r⟩ := l.1
  refine ⟨i,u (by rw [R.z]; exact ((readAns facts t).1 r).trans R.z) v ?_⟩
  intro lt
  obtain ⟨d,B,w,e,g⟩ := (l.2 i lt).1
  rw [congrFun R.s i]
  exact ⟨(readAns facts w).2 _ _ e,g⟩
end
end R5TRNest
