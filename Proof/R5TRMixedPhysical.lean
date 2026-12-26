import R5TRClosedKeysNative
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRMixed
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
open R5TRSplit (leftEnd rightEnd)
open R5TRNeighbors (shifted copy pivot)
open R5TRNest (ans)
section
variable {N : Type} [LinearOrder N] [Zero N] {P : ℕ → N → N → Prop} (B : RawModel P)

def Test (x a c i : N) := program pr_column B (B.pair x a) = B.S c →
    let H := trunk B x a
    (B.S i < count B a H → ¬ Before B (copy B a (leftEnd B a H i) (rightEnd B a H i) (piece B a H i)) (piece B a H (B.S i)))
end

theorem nativeTest {E : BTBMS.Forest} (std : BTBMS.IsStd E) (a c i : ℕ) :
    Test U (encode (enc E)) a c i := by
  rw [←encode_ofNat (α:=Addr) a]
  unfold Test
  dsimp only
  rw [R5TRClosed.trunkStd]
  unfold count copy pivot piece rightEnd leftEnd total startAt owner part add sub raiseE Before
  track_std
  rw [some_iff,encode_injective.eq_iff]
  intro h
  obtain ⟨F,s⟩ := R5TRClosedKeys.Native.site (BTBMS.Closure.std_inL std) (a:=ofNat Addr a) (by rw [h]; rfl)
  intro w
  exact R5TRClosedKeys.Native.weak std (s i (Nat.lt_of_succ_lt w)) (s _ w)

variable {f} {s a i c : M.N}

theorem physical (facts : Facts M) (r : program pr_column R (R.pair (f.p.stateAt s) a) = R.S c) (i : M.N) :
    let H := trunk R (f.p.stateAt s) a
    R.S i < count R a H → ¬ Before R (shifted R a H i) (piece R a H (R.S i)) := by
  suffices Test R (f.p.stateAt s) a c i from this r
  obtain ⟨u,v,e⟩ := f.p.valid s
  rw [←e]
  have t := transfer facts R (P:=fun {_} [_] [_] {P} B z =>
    let l := B.left (B.right z)
    let r := B.right (B.right z)
    P weakIndex (B.left z) (B.left z) → Test B (program state_pr B (B.left z))
      (B.left l) (B.right l) r) (by
      dsimp only
      refine (Raw.PR.id.left.rel Raw.PR.id.left weak_test.1).imp ?_
      unfold Test Before; dsimp only; track_pr) (by
      intro z
      simp only [weakIndex,weak_test.exact]
      rintro ⟨E,_,g,_,_⟩
      rw [program_std,ofNat_nat,encode_nat,readState g]
      exact nativeTest ((R4Forest.Histories.represented _).mpr ⟨_,g⟩) _ _ _)
    (R.pair u (R.pair (R.pair a c) i))
  simp only [R.left_pair,R.right_pair] at t
  exact t v
end
end R5TRMixed
