import R5KClosureReviewRoom
import R5KClosureReviewProof

/-! 同一层的所有分支共用一个上界，严格小于该层序型。 -/
set_option autoImplicit false
namespace R5KClosureReview
open OneY.PairPTO OneY.PairPTO.Calibration Ordinal R5KClosure Nat.Partrec
open scoped Ordinal
noncomputable section
variable (B C : Presentation)

abbrev height (k : ℕ) := type (line B C k)
abbrev ceiling (k : ℕ) := Order.succ (typein (line B C k) 0)

theorem gap (k : ℕ) : ceiling B C k < height B C k := by
  have z : len 0 = 0 := rfl
  have w : len 1 = 0 := rfl
  have l : line B C k 0 1 := by
    rw [line_eq]
    exact .inr ⟨by intro i b;omega,by intro i b;omega,
      .inr ⟨fun _ b => False.elim (by omega),.inr ⟨z.trans w.symm,by decide⟩⟩⟩
  exact (Order.succ_le_iff.mpr ((typein_lt_typein _).mpr l)).trans_lt (typein_lt_type _ _)

theorem inside {L : R5KClosure.Rel} [IsWellOrder ℕ L] (j k : ℕ)
    (h : ∀ a b t, lab b = Nat.pair j t → L a t → ∀ m, ∃ d, m < d ∧
      lab d = Nat.pair j a ∧ edges B C k d b) : ω ^ type L ≤ ceiling B C k := by
  letI : IsWellOrder ℕ (tree (edges B C k)) := (line_eq B C k) ▸ ordered B C k
  have r := R5KClosureReview.power (Nat.pair j) h
  exact (show ∀ (E : R5KClosure.Rel) [IsWellOrder ℕ E], line B C k = E →
      ω ^ type L ≤ Order.succ (typein E 0) → ω ^ type L ≤ ceiling B C k by
    rintro _ _ rfl e;exact e) _ (line_eq B C k) r

theorem start (k : ℕ) : B.otp < height B C k := by
  letI := B.wo
  have low : type B.lt ≤ ω ^ type B.lt := (isNormal_opow one_lt_omega0).strictMono.le_apply
  refine low.trans_lt (lt_of_le_of_lt ?_ (gap B C k))
  apply inside B C k
  intro a b t eq l m
  have u : 1 ∈ B.index.eval (Nat.pair a t) := by
    rw [B.computes,if_pos l];exact Part.mem_some _
  obtain ⟨n,r⟩ := Code.evaln_complete.mp u
  refine ⟨Nat.pair (Nat.pair k a) (Nat.pair n (m+1)),Nat.lt_of_succ_le ((Nat.right_le_pair _ _).trans
    (Nat.right_le_pair _ _)),by simp [lab],?_⟩
  refine ⟨?_,.inl ⟨?_,?_⟩⟩
  · rw [eq];simp [lab]
  · simp [lab]
  unfold pack
  rw [eq]
  simp only [cert,lab,val,Nat.unpair_pair]
  exact r

theorem advance {j k : ℕ} (l : C.lt j k) : ω ^ height B C j ≤ ceiling B C k := by
  apply inside B C j
  intro a b t eq h m
  have ne : j ≠ k := by rintro rfl;exact C.wo.wf.irrefl.irrefl _ l
  refine ⟨Nat.pair (Nat.pair j a) (m+1),Nat.lt_of_succ_le (Nat.right_le_pair _ _),by simp [lab],?_⟩
  unfold edges testEdge
  rw [eq]
  simp only [lab,val,Nat.unpair_pair]
  exact ⟨trivial,.inr ⟨ne,l,h⟩⟩
end
end R5KClosureReview
