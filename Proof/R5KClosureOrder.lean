import R5KClosureCode

/-! Standard order types of the uniform sum and its component trees. -/
set_option autoImplicit false
namespace R5KClosure
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA Geo Nat.Partrec Ordinal
open scoped Ordinal
noncomputable section
variable (B : Presentation)

theorem sound (a b : ℕ) (h : cert B a b) : B.lt (lab a) (lab b) := by
  have t : 1 ∈ B.index.eval (Nat.pair (lab a) (lab b)) :=
    Code.evaln_complete.mpr ⟨lab a.unpair.2,h⟩
  rw [B.computes,Part.mem_some_iff] at t
  split at t
  · assumption
  contradiction

instance ordered (n : ℕ) : IsWellOrder ℕ (tree (edge B n)) := by
  induction n with
  | zero => exact tree_wo B.wo (sound B)
  | succ n ih => exact tree_wo ih (fun _ _ h => h)

instance sum_order : IsWellOrder ℕ (sum B) where
  wf := by
    have a (k : ℕ) : ∀ i, Acc (sum B) (Nat.pair k i) := by
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro i
        induction i using (ordered B k).wf.induction with
        | h i prev =>
          constructor
          intro x l
          simp only [sum,lab,Nat.unpair_pair] at l
          rw [← Nat.pair_unpair x]
          rcases l with b|⟨b,c⟩
          · exact ih _ b _
          rw [b] at c ⊢
          exact prev _ c
    exact ⟨fun x => by simpa using a x.unpair.1 x.unpair.2⟩
  trichotomous x y a b := by
    have e := Nat.le_antisymm (Nat.le_of_not_gt fun l => b (.inl l))
      (Nat.le_of_not_gt fun l => a (.inl l))
    have f := (ordered B (lab x)).trichotomous x.unpair.2 y.unpair.2
      (fun l => a (.inr ⟨e,l⟩)) (fun l => b (.inr ⟨e.symm,by rwa [←e]⟩))
    simpa using congrArg (fun t : ℕ × ℕ => Nat.pair t.1 t.2)
      (show x.unpair = y.unpair from Prod.ext e f)

def whole : Presentation := Presentation.family (fun _ => sum B)
  ((sum_pr B).comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  (fun _ => sum_order B) 0

theorem primitive : NoSearch (whole B).index := Presentation.family_noSearch _ _ _ _

def block (n : ℕ) : tree (edge B n) ↪r sum B where
  toFun := Nat.pair n
  inj' := by intro x y e;simpa using congrArg Nat.unpair e
  map_rel_iff' := by
    intro x y
    change sum B (Nat.pair n x) (Nat.pair n y) ↔ _
    simp [sum,lab]

theorem starts : B.otp < type (tree (edge B 0)) := by
  letI := B.wo
  have low : type B.lt ≤ ω ^ type B.lt := (isNormal_opow one_lt_omega0).strictMono.le_apply
  refine low.trans_lt ?_
  apply power
  intro a b h m
  have k : 1 ∈ B.index.eval (Nat.pair a (lab b)) := by
    rw [B.computes,if_pos h];exact Part.mem_some _
  obtain ⟨t,p⟩ := Code.evaln_complete.mp k
  refine ⟨Nat.pair a (Nat.pair t (m+1)),Nat.lt_of_succ_le ((Nat.right_le_pair _ _).trans
    (Nat.right_le_pair _ _)),by simp [lab],?_⟩
  simp only [edge,Nat.rec_zero,cert,lab,Nat.unpair_pair]
  exact p

theorem growth (n : ℕ) : ω ^ type (tree (edge B n)) < type (tree (edge B (n+1))) := by
  apply power
  intro a b h m
  refine ⟨Nat.pair a (m+1),Nat.lt_of_succ_le (Nat.right_le_pair _ _),by simp [lab],?_⟩
  simp only [edge_succ,show lab (Nat.pair a (m+1)) = a by simp [lab]]
  exact h

theorem dominates : epsilonAbove B.otp ≤ (whole B).otp := by
  apply nfp_le
  intro n
  refine le_trans ?_ (block B n).ordinal_type_le
  induction n with
  | zero => exact Order.succ_le_iff.mpr (starts B)
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (opow_le_opow_right omega0_pos ih).trans (growth B n).le
end
end R5KClosure
