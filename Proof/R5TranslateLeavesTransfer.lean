import R5UpperTranslationHead

/-! 在固定程序上转移有限计算。保留配对公理。 -/
set_option autoImplicit false
namespace R5TranslateLeaves
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R5UpperTranslation
open R5UpperKB.Machine Calibration
open Raw (PR PRPred Func Pred)
open Nat.Partrec (Code)
noncomputable section
variable {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop} (R : RawModel W)
local notation "M" => RawModel.standardModel

abbrev PairLaw := PA.PairLaw R.toRaw (PA.numbers R.toRaw)

theorem num_lt (i j : ℕ) : num R i < num R j ↔ i < j := by
  induction j generalizing i with
  | zero => rw [num,R.z]; exact iff_of_false (not_lt.mpr (R.M.zero _)) (Nat.not_lt_zero _)
  | succ j ih =>
    rw [num,R.s,R.M.lt_next_iff,Nat.lt_succ_iff]
    cases i with
    | zero => rw [num,R.z]; exact iff_of_true (R.M.zero _) (Nat.zero_le _)
    | succ i => rw [num,R.s,R.M.next,Nat.succ_le_iff]; exact ih i

theorem num_inj : Function.Injective (num R) := by
  intro a b e
  exact Nat.le_antisymm (le_of_not_gt (by rw [← num_lt R,e]; exact lt_irrefl _))
    (le_of_not_gt (by rw [← num_lt R,e]; exact lt_irrefl _))

theorem num_add (x y : ℕ) : (PA.numbers R.toRaw).plus (num R x) (num R y) = num R (x+y) := by
  induction y with
  | zero => exact PA.Arithmetic.add_zero _ _
  | succ y ih => rw [num,PA.Arithmetic.add_step,ih,Nat.add_succ,num]

theorem num_mul (x y : ℕ) : (PA.numbers R.toRaw).times (num R x) (num R y) = num R (x*y) := by
  induction y with
  | zero => rw [num,PA.Arithmetic.mul_zero,Nat.mul_zero,num]
  | succ y ih => rw [num,PA.Arithmetic.mul_step,ih,num_add,Nat.mul_succ]

variable (hp : PairLaw R)
include hp

theorem num_pair (x y : ℕ) : R.pair (num R x) (num R y) = num R (Nat.pair x y) := by
  have h := hp (num R x) (num R y)
  simp only [R.less,num_lt,num_mul,num_add] at h
  rw [Nat.pair]; split
  · next e => exact (h.1 e).symm
  · next e => exact (h.2 e).symm

theorem num_left (x : ℕ) : R.left (num R x) = num R x.unpair.1 := by
  have h := num_pair R hp x.unpair.1 x.unpair.2
  rw [Nat.pair_unpair] at h
  rw [← h,R.left_pair]

theorem num_right (x : ℕ) : R.right (num R x) = num R x.unpair.2 := by
  have h := num_pair R hp x.unpair.1 x.unpair.2
  rw [Nat.pair_unpair] at h
  rw [← h,R.right_pair]

theorem finite_run {c : Code} (ns : NoSearch c) {x y : ℕ} (v : (M).run c x y) :
    R.run c (num R x) (num R y) := by
  induction c generalizing x y with
  | zero => rw [(M).zero_eq] at v; rw [R.zero_eq,v]; rfl
  | succ => rw [(M).succ_eq] at v; rw [R.succ_eq,v]; rfl
  | left => rw [(M).left_eq] at v; rw [R.left_eq,v,num_left R hp]; rfl
  | right => rw [(M).right_eq] at v; rw [R.right_eq,v,num_right R hp]; rfl
  | pair a b i j =>
    obtain ⟨u,w,h,k,rfl⟩ := ((M).pair_eq _ _ _ _).mp v
    exact (R.pair_eq _ _ _ _).mpr ⟨_,_,i ns.1 h,j ns.2 k,(num_pair R hp _ _).symm⟩
  | comp a b i j =>
    obtain ⟨u,h,k⟩ := ((M).comp_eq _ _ _ _).mp v
    exact (R.comp_eq _ _ _ _).mpr ⟨_,j ns.2 h,i ns.1 k⟩
  | prec a b i j =>
    obtain ⟨u,w,rfl⟩ : ∃ u w, Nat.pair u w = x := ⟨_,_,Nat.pair_unpair _⟩
    rw [← num_pair R hp]
    induction w generalizing y with
    | zero => exact (R.prec_zero _ _ _ _).mpr (i ns.1 (((M).prec_zero _ _ _ _).mp v))
    | succ w ih =>
      obtain ⟨t,h,k⟩ := ((M).prec_succ a b u w y).mp v
      refine (R.prec_succ _ _ _ _ _).mpr ⟨_,ih h,?_⟩
      rw [num_pair R hp,num_pair R hp]
      exact j ns.2 k
  | rfind' => exact ns.elim

theorem prog_num {f : ℕ → ℕ} (p : Prog f) (n : ℕ) : p.val R (num R n) = num R (f n) := by
  apply R.functional p.code (num R n) _ _ (R.total _ p.ns _).choose_spec
  exact finite_run R hp p.ns (Part.eq_some_iff.mp (p.eval n))

theorem run_num {P : ℕ → Prop} (p : Test P) (n : ℕ) : Run R p (num R n) ↔ P n := by
  have h : R.run p.code (num R n) (p.val R (num R n)) := (R.total _ p.ns _).choose_spec
  rw [Run,R.run_iff h,prog_num R hp]
  change num R 1 = _ ↔ _
  rw [(num_inj R).eq_iff]
  split <;> simp_all

theorem pred_num {P : Pred} (p : PRPred P) (n : ℕ) : P R (num R n) ↔ P M n := by
  obtain ⟨c,ns,e⟩ := p
  obtain ⟨u,t⟩ := (M).total _ ns n
  refine (e R _).symm.trans (Iff.trans ?_ (e M n))
  rw [R.run_iff (finite_run R hp ns t),(M).run_iff t]
  exact (num_inj R).eq_iff (a:=1) (b:=u)

def Large (x : α) := ∀ n, num R n < x

omit hp in
theorem below (n : ℕ) {x : α} (a : x < num R n) : ∃ i, x = num R i := by
  induction n with
  | zero => rw [num,R.z] at a; exact (not_lt.mpr (R.M.zero _) a).elim
  | succ n ih =>
    rw [num,R.s] at a
    exact (R.M.cleave a).elim ih (fun e => ⟨n,e⟩)

omit hp in
theorem spill {P : α → Prop} (d : Geo.Ad R.M P) (a : ∀ n, P (num R n)) :
    (∀ x, P x) ∨ ∃ b, Large R b ∧ ¬P b ∧ ∀ x, x < b → P x := by
  by_cases e : ∀ x, P x
  · exact .inl e
  obtain ⟨b,z,m⟩ := R.M.least d.neg (not_forall.mp e)
  right
  refine ⟨b,fun n => lt_of_not_ge ?_,z,fun x h => Classical.byContradiction fun k => (not_le.mpr h) (m x k)⟩
  intro l
  have h : b < num R (n+1) := by rw [num,R.s]; exact R.M.lt_next_iff.mpr l
  obtain ⟨i,rfl⟩ := below R _ h
  exact z (a i)

omit hp in
theorem large_before {b : α} (h : Large R b) : ∃ x, Large R x ∧ x < b := by
  rcases R.cases_num b with rfl|⟨x,rfl⟩
  · exact (lt_irrefl _ (h 0)).elim
  refine ⟨x,fun i => ?_,by rw [R.s]; exact R.M.lt_next _⟩
  have a := h (i+1)
  rw [num,R.s,R.M.lt_next_iff,R.M.next] at a
  exact a

theorem window {P : Pred} (p : PRPred P) (ok : ∀ x, ∃ y, P M (Nat.pair x y)) :
    let Q := fun x => ∃ y, P R (R.pair x y)
    (∀ x, Q x) ∨ ∃ b, Large R b ∧ ¬Q b ∧ ∀ x, x < b → Q x := by
  refine spill R ?_ ?_
  · rw [R.p]
    exact R.M.ex (p:=fun x y => P R (R.M.pair x y))
      (fun a b => (Raw.admissible R p).subst (a.pair b))
  intro n
  obtain ⟨y,h⟩ := ok n
  exact ⟨num R y,by rw [num_pair R hp,pred_num R hp p]; exact h⟩

theorem universal {P : Pred} (p : PRPred P) (ok : ∀ x, P M x) :
    (∀ x, P R x) ∨ ∃ b, Large R b ∧ ¬P R b ∧ ∀ x, x < b → P R x :=
  spill R (Raw.admissible R p) (fun n => (pred_num R hp p n).mpr (ok n))
end
end R5TranslateLeaves
