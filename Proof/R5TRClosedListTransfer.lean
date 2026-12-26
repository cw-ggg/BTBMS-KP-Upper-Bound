import R5TRClosedListNative
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRClosedList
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
open R5TRClosed (shape key pr_norm pool compareAt record)
open R5TRSplit (count owner leftEnd rightEnd piece width readCol parentAt)
section
variable {N : Type} [LinearOrder N] [Zero N] {P : ℕ → N → N → Prop} (R : RawModel P)

abbrev norm (a H : N) := program pr_norm R (R.pair (program pr_number R a) H)
abbrev rest (a H i : N) := norm R a (part R H (leftEnd R a H i) (width R H))

def Aligned (a H b J i : N) := leftEnd R a H i = leftEnd R b J i ∧
  Before R (rest R a H i) (rest R b J i)

def Rule (a H b J i : N) := Aligned R a H b J i → i < count R b J ∧ (i < count R a H →
    Before R (norm R a (piece R a H i)) (norm R b (piece R b J i)) ∨
    norm R a (piece R a H i) = norm R b (piece R b J i) ∧ Aligned R a H b J (R.S i))
end
variable {M : Model} [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {x a c : M.N}

theorem initial (facts : Facts M) (v : Valid R x)
    (h : program pr_column R (R.pair x a) = R.S c) :
    offset R x a R.zero = R.zero ∧ rest R a (trunk R x a) R.zero = key R x a := by
  have g := fun l => ((shape facts v a c R.zero h).1 l).1
  have tr := transfer facts R (P:=fun B t =>
    let a := B.left t
    let H := B.right t
    (B.zero < width B H → parentAt B H B.zero = owner B a) →
      leftEnd B a H B.zero = B.zero ∧ rest B a H B.zero = norm B a H)
    (by dsimp only; track_pr) (by
      intro t
      dsimp only [rest,norm,leftEnd,owner,startAt,width,parentAt,readCol,part]
      action_std
      simp only [encode_injective.eq_iff]
      exact Native.first) (R.pair a (trunk R x a))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr g

theorem step (facts : Facts M) (v : Valid R x)
    (h : program pr_column R (R.pair x a) = R.S c) (b J i : M.N) :
    Rule R a (trunk R x a) b J i := by
  have g := fun j l => ((shape facts v a c j h).1 l).2
  generalize trunk R x a = H at g ⊢
  have tr := transferEx facts R (P:=fun B z =>
    let t := B.left z
    let j := B.right z
    let a := B.left (B.left t)
    let H := B.right (B.left t)
    let b := B.left (B.left (B.right t))
    let J := B.right (B.left (B.right t))
    let i := B.right (B.right t)
    (j < width B H → ¬ parentAt B H j < owner B a) → Rule B a H b J i)
    (by dsimp only; unfold Rule Aligned Before; track_pr) (by
      intro z
      dsimp only [Rule,Aligned,Before,rest,norm,count,piece,rightEnd,leftEnd,owner,startAt,total,width,parentAt,readCol,part]
      track_std
      simp only [lPair,rPair,encode_injective.eq_iff]
      by_cases e : ∀ j, j < (ofNat Expr (U.right (U.left z))).columns.length →
          ¬ R5TRSplit.lead (R5TRSplit.source (ofNat Expr (U.right (U.left z))) j) <
            number (ofNat Addr (U.left (U.left z))) + 1
      · exact ⟨0,fun _ ⟨p,l⟩ => Native.shrink e p l⟩
      obtain ⟨j,u⟩ := not_forall.mp e
      exact ⟨j,fun t => (u t).elim⟩) (R.pair (R.pair a H) (R.pair (R.pair b J) i))
  obtain ⟨j,t⟩ := tr
  simp only [R.left_pair,R.right_pair] at t
  exact t (g j)
end
end R5TRClosedList
