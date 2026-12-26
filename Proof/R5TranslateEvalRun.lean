import R5TranslateEvalMono
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TranslateEval
open OneY.PairPTO OneY.PairPTO.ACA R5UpperTranslation R5UpperKB.Machine
open R5TranslateVerified (twice twice_zero twice_succ pr_twice plainProg Plain)
open Raw (PR PRPred Func Pred)
open Nat.Partrec (Code)
open scoped Classical
noncomputable section
local notation "M" => RawModel.standardModel
variable {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop} (R : RawModel W)
open R5TranslateLeaves (T B)
theorem run0 (x y : α) : run R (num R 0) x y ↔ y = R.zero := by
  rw [run_iff]; simp only [atom0 R le_rfl,exists_and_right]
  exact and_iff_right ⟨x,ltS R x⟩

theorem run1 (x y : α) : run R (num R 1) x y ↔ y = R.S x := by
  rw [run_iff]; simp only [atom1 R le_rfl,exists_and_right]
  exact and_iff_right ⟨x,ltS R x⟩

theorem run2 (x y : α) : run R (num R 2) x y ↔ y = R.left x := by
  rw [run_iff]; simp only [atom2 R le_rfl,exists_and_right]
  exact and_iff_right ⟨x,ltS R x⟩

theorem run3 (x y : α) : run R (num R 3) x y ↔ y = R.right x := by
  rw [run_iff]; simp only [atom3 R le_rfl,exists_and_right]
  exact and_iff_right ⟨x,ltS R x⟩


theorem runJ (a b x y : α) : run R (J R a b) x y ↔
    ∃ u v, run R a x u ∧ run R b x v ∧ y = R.pair u v := by
  rw [run_iff]; simp only [pair R le_rfl]
  constructor
  · rintro ⟨_,_,u,v,p,q,e⟩; exact ⟨u,v,⟨_,p⟩,⟨_,q⟩,e⟩
  rintro ⟨u,v,p,q,rfl⟩
  obtain ⟨t,h,_,m,n⟩ := higher R p q x
  exact ⟨t,h,u,v,n,m,rfl⟩

theorem runC (a b x y : α) : run R (C R a b) x y ↔ ∃ u, run R b x u ∧ run R a u y := by
  rw [run_iff]; simp only [compose R le_rfl]
  constructor
  · rintro ⟨_,_,u,p,q⟩; exact ⟨u,⟨_,p⟩,⟨_,q⟩⟩
  rintro ⟨u,p,q⟩
  obtain ⟨t,h,_,m,n⟩ := higher R p q x
  exact ⟨t,h,u,n,m⟩

theorem runI0 (a b x y : α) : run R (I R a b) (R.pair x R.zero) y ↔ run R a x y := by
  rw [run_iff]; simp only [start R le_rfl]
  constructor
  · rintro ⟨_,_,v⟩; exact ⟨_,v⟩
  intro v
  obtain ⟨t,h,_,_,m⟩ := higher R v v (R.pair x R.zero)
  exact ⟨t,h,m⟩
theorem runIS (a b x i y : α) : run R (I R a b) (R.pair x (R.S i)) y ↔
    ∃ v, run R (I R a b) (R.pair x i) v ∧ run R b (R.pair x (R.pair i v)) y := by
  rw [run_iff]; simp only [step R le_rfl]
  constructor
  · rintro ⟨t,_,v,p,q⟩
    exact ⟨v,⟨_,raise R p (ltS R _).le le_rfl⟩,⟨_,q⟩⟩
  rintro ⟨v,p,q⟩
  obtain ⟨t,h,m,n,_⟩ := higher R p q (R.pair x (R.S i))
  exact ⟨t,h,v,m,n⟩

theorem runS1 (a x i y : α) : run R (S R a) (R.pair x i) y ↔
    (y=i ∧ run R a (R.pair x i) R.zero) ∨ (run R (S R a) (R.pair x (R.S i)) y ∧
      ∃ v, run R a (R.pair x i) v ∧ v ≠ R.zero) := by
  rw [run_iff]; simp only [find R le_rfl]
  constructor
  · rintro ⟨t,_,v,p,q⟩
    split at q
    · next e => exact .inl ⟨q,_,e ▸ p⟩
    · next e => exact .inr ⟨⟨_,raise R q (ltS R _).le le_rfl⟩,v,⟨_,p⟩,e⟩
  rintro (⟨rfl,p⟩|⟨p,v,q,e⟩)
  · obtain ⟨t,h,_,_,m⟩ := higher R p p (R.pair x y)
    exact ⟨t,h,_,m,by rw [if_pos rfl]⟩
  obtain ⟨t,h,m,n,_⟩ := higher R p q (R.pair x i)
  exact ⟨t,h,_,n,by rw [if_neg e]; exact m⟩

theorem pair_fn {x y : α → α} (a : Geo.Fn R.M x) (b : Geo.Fn R.M y) :
    Geo.Fn R.M (fun i => R.pair (x i) (y i)) := by rw [R.p]; exact a.pair b

theorem runS_le {a x i y : α} (h : run R (S R a) (R.pair x i) y) : i ≤ y := by
  obtain ⟨t,q⟩ := h
  have d : Geo.Ad R.M (fun f => f ≤ t → ∀ j, Done R t (S R a) f (R.pair x j) y → j ≤ y) := by
    apply (R.M.idFn.le (R.M.K _)).imp
    apply R.M.all
    intro f j p v
    exact (ad_done R (R.M.K _) (R.M.K _) p (pair_fn R (R.M.K _) v) (R.M.K _)).imp (v.le (R.M.K _))
  refine R.M.ind d ?_ ?_ t le_rfl i q
  · intro _ j r; rw [← R.z] at r; exact (empty R _ _ _ _ r).elim
  intro f ih l j r
  rw [← R.s] at l r
  obtain ⟨_,v,_,e⟩ := (find R l _ _ _ _).mp r
  split at e
  · exact e.symm.le
  exact (ltS R _).le.trans (ih ((ltS R _).le.trans l) _ e)

theorem runS (a x i y : α) : run R (S R a) (R.pair x i) y ↔
    ¬ y < i ∧ run R a (R.pair x y) R.zero ∧
    ∀ j, ¬ j < i → j < y → ∃ v, run R a (R.pair x j) v ∧ v ≠ R.zero := by
  have d := ad_run R (R.M.K (S R a)) (pair_fn R (R.M.K x) R.M.idFn) (R.M.K y)
  constructor
  · intro u
    have l := runS_le R u
    have b := R5TranslateLeaves.segment R d (y:=y) u (fun j _ r h =>
      (((runS1 R a x j y).mp h).resolve_left (fun e => r.ne' e.1)).1)
    have w := ((runS1 R a x y y).mp (b y l le_rfl)).resolve_right
      (fun e => (ltS R _).not_ge (runS_le R e.1))
    refine ⟨not_lt.mpr l,w.2,fun j m n => ?_⟩
    exact (((runS1 R a x j y).mp (b j (le_of_not_gt m) n.le)).resolve_left
      (fun e => n.ne' e.1)).2
  rintro ⟨l,z,b⟩
  by_contra h
  have v := R5TranslateLeaves.segment R d.neg (y:=y) h (fun j m n u w =>
    u ((runS1 R a x j y).mpr (.inr ⟨w,b j (not_lt.mpr m) n⟩)))
  exact v _ (le_of_not_gt l) le_rfl ((runS1 R a x y y).mpr (.inl ⟨rfl,z⟩))
end
end R5TranslateEval
