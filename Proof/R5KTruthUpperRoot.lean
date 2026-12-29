import R5KTruthUpperRank

/-! 上界正式版的同一受检树。无效码和空根沿用原顺序。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace R5KTruthUpper
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open OneY.PairPTO OneY.PairPTO.ACA Calibration Second Ordinal OmegaY.PTO.Gap
open R5AdmissibleDomain (S sizeS low standard_valid)
open R5AdmissibleRoot (accepts valid earlier read position)
open R5UpperChecker (checker proofs)
open R5KClosure (tree)
open R5UpperKB.Machine (implementation)
open R5TranslateCombined.Eval (checked)
open R5KFullRoute (κ)
open R5KFairOrdinary (B)
open scoped Classical Ordinal

/-- 每个头有自己的预算，先计无效码，随后按自然数票头依次累加。 -/
def offset : ℕ → O := Nat.rec ω (fun n a => a + fee n)

theorem room (h : ℕ) : offset h < sizeS := by
  induction h with
  | zero => exact large
  | succ n ih => exact add ih (small_fee n)

theorem climbs : Monotone offset := monotone_nat_of_le_succ (fun _ => le_self_add)

def inside (h : ℕ) (u : List ℕ) : O := if a : accepts checker h then
  @typein _ _ (ordered a) (pack u) else 0

def cost : List ℕ → O
  | [] => sizeS
  | h::u => offset h + inside h u

variable {h k : ℕ} {u v : List ℕ}

theorem accepted (a : valid checker (h::u)) : accepts checker h := by
  have b : R5AdmissibleRoot.enabled checker R5AdmissibleRoot.root h := a.1
  simpa [R5AdmissibleRoot.enabled,R5AdmissibleRoot.root] using b

theorem cost_lt (a : valid checker (h::u)) : cost (h::u) < offset (h+1) := by
  change offset h + inside h u < offset h + fee h
  rw [inside,fee,dif_pos (accepted a),dif_pos (accepted a)]
  exact add_lt_add_right (@typein_lt_type _ _ (ordered (accepted a)) _) _

theorem cost_le (u) : ω ≤ cost u := by
  cases u with
  | nil => exact large.le
  | cons h u => exact (show ω ≤ offset h from climbs (Nat.zero_le h)).trans le_self_add

theorem cost_mono (a : valid checker u) (b : valid checker v) (t : KB.Before u v) : cost u < cost v := by
  cases u with
  | nil => exact t.elim
  | cons h u =>
    cases v with
    | nil => exact (cost_lt a).trans (room _)
    | cons k v =>
      rcases t with l|⟨rfl,p⟩
      · exact (cost_lt a).trans_le ((climbs (show h+1 ≤ k from l)).trans le_self_add)
      rw [cost,cost,inside,inside,dif_pos (accepted a),dif_pos (accepted a)]
      letI := ordered (accepted a)
      exact add_lt_add_right ((typein_lt_typein _).mpr (compare a b p)) _

def rank (x : ℕ) : O := if R5AdmissibleRoot.good checker x then cost (read x) else x

theorem rises {x y} (l : earlier checker x y) : rank x < rank y := by
  unfold rank
  rcases l with ⟨p,q⟩|⟨p,q,t⟩
  · rw [if_neg p]
    split
    · exact (natCast_lt_omega0 x).trans_le (cost_le _)
    exact Nat.cast_lt.mpr (q.resolve_left (by assumption))
  rw [if_pos p,if_pos q]
  exact cost_mono p q t

theorem minimal (x : ℕ) : @typein _ _ (R5AdmissibleRoot.ordered ok) x ≤ rank x := by
  letI := R5AdmissibleRoot.ordered ok
  induction x using (R5AdmissibleRoot.ordered ok).wf.induction with
  | h x ih =>
    apply le_of_forall_lt
    intro a l
    obtain ⟨y,rfl⟩ := typein_surj (earlier checker) (l.trans (typein_lt_type ..))
    have v := (typein_lt_typein _).mp l
    exact (ih _ v).trans_lt (rises v)

theorem root_exact : position ok [] = sizeS := by
  apply le_antisymm _ (R5AdmissibleRoot.size_root proofs low standard_valid)
  apply (minimal _).trans
  have g : R5AdmissibleRoot.good checker (Encodable.encode ([] : List ℕ)) := by
    simp only [R5AdmissibleRoot.good,R5AdmissibleRoot.read,Denumerable.ofNat_encode]; trivial
  rw [rank,if_pos g,R5AdmissibleRoot.read,Denumerable.ofNat_encode,cost]
  exact le_rfl

abbrev upperOrder := R5AdmissibleRoot.declared (implementation checked) ok

theorem order_exact : upperOrder.otp = sizeS + 1 := by
  rw [upperOrder,R5AdmissibleRoot.root_last,root_exact]

end R5KTruthUpper
