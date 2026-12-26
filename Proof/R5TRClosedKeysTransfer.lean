import R5TRClosedKeysNative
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
open R5TRSplit (leftEnd rightEnd)
open R5TRNeighbors (shifted copy pivot)
open R5TRNest (ans)
section
variable {N : Type} [LinearOrder N] [Zero N] {P : ℕ → N → N → Prop} (B : RawModel P)

def Test (x a c i j n : N) := program pr_column B (B.pair x a) = B.S c → ans B x a = B.zero →
    let H := trunk B x a
    (i < count B a H → raw B (piece B a H i) j = B.S (B.S n) →
      n = owner B a ∨ add B (owner B a) (leftEnd B a H i) < n) ∧
    (B.S i < count B a H → ¬ Before B (copy B a (leftEnd B a H i) (rightEnd B a H i) (piece B a H i)) (piece B a H (B.S i)))
end

theorem nativeTest {E : BTBMS.Forest} (std : BTBMS.IsStd E) (a c i j n : ℕ) :
    Test U (encode (enc E)) a c i j n := by
  rw [←encode_ofNat (α:=Addr) a]
  unfold Test
  dsimp only
  rw [R5TRClosed.trunkStd]
  unfold count ans raw copy pivot piece rightEnd leftEnd total startAt owner part add sub raiseE Before
  track_std
  have none (o : Option ℕ) : encode o = 0 ↔ o = none := @encode_injective _ _ |>.eq_iff (a:=o) (b:=none)
  rw [some_iff,none,encode_injective.eq_iff]
  intro h z
  obtain ⟨F,s⟩ := Native.site (BTBMS.Closure.std_inL std) (a:=ofNat Addr a) (by rw [h]; rfl)
  constructor
  · intro w g
    apply Native.safe (BTBMS.Closure.std_inL std) z (s _ w)
    change (R5TRReadback.tapes (encode (Native.cut (ofNat Addr a) (R5TRClosed.Range.trunk (enc E) (ofNat Addr a)) i))).1[j]?.getD 0 = n+2 at g
    generalize (R5TRReadback.tapes _).1 = L at g ⊢
    cases e : L[j]? with
    | none => rw [e] at g; cases g
    | some y => rw [e] at g; exact g ▸ List.mem_of_getElem? e
  intro w
  exact Native.weak std (s i (Nat.lt_of_succ_lt w)) (s _ w)

variable {f} {s a i : M.N}

theorem transferTest (facts : Facts M) (cl : Closed f s a) (i j n : M.N) :
    let H := trunk R (f.p.stateAt s) a
    (i < count R a H → raw R (piece R a H i) j = R.S (R.S n) →
      n = owner R a ∨ add R (owner R a) (leftEnd R a H i) < n) ∧
    (R.S i < count R a H → ¬ Before R (shifted R a H i) (piece R a H (R.S i))) := by
  obtain ⟨c,r,z⟩ := cl
  suffices Test R (f.p.stateAt s) a c i j n from this r ((R5TRNest.readAns facts r).1 z)
  obtain ⟨u,v,e⟩ := f.p.valid s
  rw [←e]
  have t := transfer facts R (P:=fun {_} [_] [_] {P} B z =>
    let l := B.left (B.right z)
    let r := B.right (B.right z)
    P weakIndex (B.left z) (B.left z) → Test B (program state_pr B (B.left z))
      (B.left l) (B.right l) (B.left r) (B.left (B.right r)) (B.right (B.right r))) (by
      dsimp only
      refine (Raw.PR.id.left.rel Raw.PR.id.left weak_test.1).imp ?_
      unfold Test Before ans; dsimp only; track_pr) (by
      intro z
      simp only [weakIndex,weak_test.exact]
      rintro ⟨E,_,g,_,_⟩
      rw [program_std,ofNat_nat,encode_nat,readState g]
      exact nativeTest ((R4Forest.Histories.represented _).mpr ⟨_,g⟩) _ _ _ _ _)
    (R.pair u (R.pair (R.pair a c) (R.pair i (R.pair j n))))
  simp only [R.left_pair,R.right_pair] at t
  exact t v
end
end R5TRClosedKeys
