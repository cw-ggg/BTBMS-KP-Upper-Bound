import R5TRRankOrdinary
import R5TRRankSpecial

/-! Uniform all-length statements for genuine finite histories. -/
set_option autoImplicit false
namespace R5TRRank
open BTBMS BTBMS.Scan BTBMS.Closure

theorem step {A B : Forest} {b n : ℕ} (hL : InL A) (h : Good b A)
    (he : expand A n = some B) : Good b B := by
  by_cases z : A = Tree.empty
  · subst z; rw [expand_empty] at he; cases he; exact h
  obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp (stepKind_isSome z hL.1 hL.2.1)
  cases k with
  | deletion =>
    rw [expand_deletion hk,Option.some.injEq] at he
    subst B; exact spxAll_dropLast h
  | ordinary => exact ordinary hL h hk he
  | special => exact special hL h hk he

theorem std_return {A : Forest} (h : IsStd A) {e0 e : EntryAddr} {x0 x : ℕ × Forest}
    (h0 : A.entryAt e0 = some x0) (he : A.entryAt e = some x) (hr : IsOwnerReturn A e0 e) :
    g x.2 < g x0.2 := by
  have ex : ∃ b, Good b A := by
    clear h0 he hr
    induction h with
    | seed m => exact ⟨_,seed_good m⟩
    | expand n hs e ih =>
      obtain ⟨b,v⟩ := ih
      exact ⟨b,step (std_inL hs) v e⟩
  exact returns ex.choose_spec h0 he hr

theorem trail {b : ℕ} (ns : List ℕ) {A B : Forest} (hL : InL A) (h : Good b A)
    (hv : ns.foldlM paperOp A = some B) : Good b B := by
  induction ns generalizing A with
  | nil => change some A = some B at hv; cases hv; exact h
  | cons n ns ih =>
    rw [List.foldlM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at hv
    obtain ⟨C,hc,hv⟩ := hv
    have ne : A ≠ Tree.empty := by rintro rfl; change none = some C at hc; contradiction
    rw [← expand_eq_paperOp ne hL.1 hL.2.1] at hc
    exact ih (inL_expand hL hc) (step hL h hc) hv

theorem ceiling (m : ℕ) (ns : List ℕ) {B : Forest} (hv : ns.foldlM paperOp (seed m) = some B) :
    Good (m-1) B := trail ns (seed_inL m) (seed_good m) hv

end R5TRRank
