import R5TranslateEvalFold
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

def block (x : α) := twice R (twice R x)
def four (x : α) := R.S (R.S (R.S (R.S x)))
def J (c d : α) := block R (R.S (R.pair c d))
def I (c d : α) := R.S (J R c d)
def C (c d : α) := R.S (I R c d)
def S (c : α) := R.S (R.S (R.S (block R (R.S c))))

theorem block_zero : block R R.zero = R.zero := by simp only [block,twice_zero]
theorem block_step (x : α) : block R (R.S x) = four R (block R x) := by
  simp only [block,four,twice_succ]

theorem half (x : α) : x ≤ twice R x := by
  have d := sub_fn R (⟨fun r x => twice r x,pr_twice PR.id⟩ : T) R.M.idFn
  refine R.M.ind (R.M.idFn.le d) (R.M.zero _) ?_ x
  intro i h
  change R.M.S i ≤ twice R (R.M.S i)
  rw [← R.s,twice_succ,succ_le]
  exact h.trans_lt ((ltS R _).trans (ltS R _))

theorem smaller (x : α) : x < block R (R.S x) :=
  (ltS R x).trans_le ((half R _).trans (half R _))

theorem lessJ (a b : α) : a < J R a b ∧ b < J R a b := by
  have l := R.left_le a b
  have r := R.right_le a b
  rw [R.less] at l r
  exact ⟨(le_of_not_gt l).trans_lt (smaller R _),(le_of_not_gt r).trans_lt (smaller R _)⟩

def advance : T :=
  let t := T.id.r.r
  ⟨fun r z => condV (t.r.get r z = num r 3) (r.pair (r.S (t.l.get r z)) r.zero)
    (r.pair (t.l.get r z) (r.S (t.r.get r z))),
    pr_if (t.r.pr.eq (pr_num 3)) (t.l.pr.succ.pair PR.zero) (t.l.pr.pair t.r.pr.succ)⟩

def decoder := loop ((T.lit 0).pair (T.lit 0)) advance
def parts (k : α) := decoder.get R (R.pair R.zero k)

theorem parts_step (k : α) : parts R (R.S k) =
    condV (R.right (parts R k) = num R 3) (R.pair (R.S (R.left (parts R k))) R.zero)
      (R.pair (R.left (parts R k)) (R.S (R.right (parts R k)))) := by
  change iter R _ advance _ (R.S k) = _
  rw [iter_step]; simp only [advance,T.l,T.r,T.id,R.right_pair]; rfl

theorem tick (k q : α) (i : ℕ) (h : parts R k = R.pair q (num R i)) (l : i ≠ 3) :
    parts R (R.S k) = R.pair q (num R (i+1)) := by
  rw [parts_step,h,R.left_pair,R.right_pair,condV,if_neg (fun e => l (R5TranslateLeaves.num_inj R e))]
  rfl

theorem parts_block (x : α) : parts R (block R x) = R.pair x R.zero := by
  have d := sub_fn R (⟨fun r i => parts r (block r i),decoder.pr.comp
    (PR.zero.pair (pr_twice (pr_twice PR.id)))⟩ : T) R.M.idFn
  have r : Geo.Fn R.M (fun i => R.pair i R.zero) := by rw [R.p]; exact R.M.idFn.pair (R.M.K _)
  refine R.M.ind (d.eq r) ?_ ?_ x
  · change parts R (block R 0) = _
    rw [← R.z,block_zero]; exact iter_zero R ((T.lit 0).pair (T.lit 0)) advance R.zero
  intro i h
  change parts R (block R (R.M.S i)) = _
  have a := tick R (block R i) i 0 h (by decide)
  have b := tick R _ _ 1 a (by decide)
  have c := tick R _ _ 2 b (by decide)
  rw [← R.s,block_step,four,parts_step,c,R.right_pair,R.left_pair,condV,if_pos rfl]

theorem dJ (a b : α) : parts R (J R a b) = R.pair (R.S (R.pair a b)) (num R 0) := parts_block R _
theorem dI (a b : α) : parts R (I R a b) = R.pair (R.S (R.pair a b)) (num R 1) :=
  tick R _ _ 0 (dJ R _ _) (by decide)
theorem dC (a b : α) : parts R (C R a b) = R.pair (R.S (R.pair a b)) (num R 2) :=
  tick R _ _ 1 (dI R _ _) (by decide)
theorem dS (a : α) : parts R (S R a) = R.pair (R.S a) (num R 3) :=
  tick R _ _ 2 (tick R _ _ 1 (tick R _ _ 0 (parts_block R _) (by decide)) (by decide)) (by decide)

theorem cases4 (k : α) : ∃ p, k = block R p ∨ k = R.S (block R p) ∨
    k = R.S (R.S (block R p)) ∨ k = R.S (R.S (R.S (block R p))) := by
  have d : Geo.Fn R.M (fun i => block R (R.S i)) :=
    term_fn R ⟨fun r i => block r (r.S i),pr_twice (pr_twice PR.id.succ)⟩
  obtain ⟨p,h,m⟩ := R.M.least ((R.M.K k).lt d) ⟨k,smaller R _⟩
  have u : block R p ≤ k := by
    rcases prev R p with e|⟨a,e⟩
    · rw [e,block_zero]; exact base R _
    rw [e]; exact le_of_not_gt (fun y => (ltS R a).not_ge (e ▸ m a y))
  rw [block_step,four] at h
  refine ⟨p,?_⟩
  rcases lt_or_eq_of_le ((lt_succ R).mp h) with h|e
  · rcases lt_or_eq_of_le ((lt_succ R).mp h) with h|e
    · rcases lt_or_eq_of_le ((lt_succ R).mp h) with h|e
      · exact .inl (le_antisymm ((lt_succ R).mp h) u)
      exact .inr (.inl e)
    exact .inr (.inr (.inl e))
  exact .inr (.inr (.inr e))

theorem shapes (k : α) : k = num R 0 ∨ k = num R 1 ∨ k = num R 2 ∨ k = num R 3 ∨
    (∃ a b, k = J R a b) ∨ (∃ a b, k = I R a b) ∨ (∃ a b, k = C R a b) ∨ ∃ a, k = S R a := by
  obtain ⟨p,h⟩ := cases4 R k
  rcases prev R p with e|⟨q,e⟩
  · rw [e,block_zero] at h
    exact h.imp_right (fun j => j.imp_right (fun l => l.imp_right Or.inl))
  rw [e] at h
  right; right; right; right
  rcases h with h|h|h|h
  · left; exact ⟨_,_,by unfold J; rw [R.pair_unpair,h]⟩
  · right; left; exact ⟨_,_,by unfold I J; rw [R.pair_unpair,h]⟩
  · right; right; left; exact ⟨_,_,by unfold C I J; rw [R.pair_unpair,h]⟩
  exact .inr (.inr (.inr ⟨q,h⟩))
end
end R5TranslateEval
