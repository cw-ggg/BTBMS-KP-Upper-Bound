import R5KFairLevels

/-! First letters of genuine columns. A cut repeats a high suffix. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairSpan
open R5KFairLevels (O)
open Ordinal
abbrev Letters := List ℕ

def times (x : Letters) (n : ℕ) := (List.replicate n x).flatten
theorem times_next (x : Letters) (n : ℕ) : times x (n+1) = times x n ++ x := by
  simp [times,List.replicate_succ']

inductive Step : Letters → Letters → Prop where
  | drop (x : Letters) (a : ℕ) : Step x (x ++ [a])
  | cut (x t : Letters) (a n : ℕ) (h : ∀ i ∈ t, a < i) :
      Step (x ++ t ++ times (a::t) (n+1)) (x ++ t ++ [a+1])

variable {x y z : Letters} {α β : O}

theorem Step.left (s : Step y x) (z : Letters) : Step (z ++ y) (z ++ x) := by
  cases s with
  | drop x a => simpa using Step.drop (z ++ y) a
  | cut u t a n h => simpa using Step.cut (z ++ u) t a n h

inductive Tall : Letters → O → Prop where
  | zero {x : Letters} : Tall x 0
  | up {x y : Letters} {α : O} : Step y x → Tall y α → Tall x (Order.succ α)
  | via {x y : Letters} {α : O} : Step y x → Tall y α → Tall x α
  | lim {x : Letters} {α : O} (l : Order.IsSuccLimit α) (f : ℕ → O)
      (cof : ∀ β < α, ∃ n, β < f n) (points : ∀ n, Tall x (f n)) : Tall x α

theorem Tall.append (a : Tall x α) (b : Tall y β) : Tall (x ++ y) (α + β) := by
  induction b with
  | @zero v =>
    rw [add_zero]
    induction v using List.reverseRecOn with
    | nil => simpa using a
    | append_singleton v i ih => rw [← List.append_assoc]; exact .via (.drop _ i) ih
  | up s _ ih => rw [show ∀ b : O, α + Order.succ b = Order.succ (α + b) from fun b => (add_assoc α b 1).symm]; exact .up (s.left x) ih
  | via s _ ih => exact .via (s.left x) ih
  | @lim v γ l f cof _ ih =>
    refine .lim (isSuccLimit_add _ l) (fun n => α + f n) ?_ ih
    intro b lt
    obtain ⟨c,k,p⟩ := ((isNormal_add_right α).lt_iff_exists_lt l).mp lt
    obtain ⟨n,q⟩ := cof c k
    exact ⟨n,p.trans ((isNormal_add_right α).strictMono q)⟩

theorem Tall.repeat (h : Tall x α) (n : ℕ) : Tall (times x n) (α * (n : O)) := by
  induction n with
  | zero => simp; exact .zero
  | succ n ih => rw [times_next,R5KFairCompile.castNext,Ordinal.mul_succ]; exact ih.append h

theorem Tall.one (h : x ≠ []) : Tall x 1 := by
  induction x using List.reverseRecOn with
  | nil => contradiction
  | append_singleton t i _ => rw [← show Order.succ (0 : O) = 1 from zero_add _]; exact .up (.drop t i) .zero

theorem Tall.extend (h : Tall x α) (t : Letters) : Tall (x ++ t) α := by
  simpa using h.append (Tall.zero (x := t))

def shift (x : Letters) := x.map Nat.succ
@[simp] theorem shift_append (x t : Letters) : shift (x ++ t) = shift x ++ shift t := List.map_append
@[simp] theorem shift_times (x : Letters) (n : ℕ) : shift (times x n) = times (shift x) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [times_next,shift_append,ih,times_next]

theorem Step.lifted (s : Step y x) : Step (shift y) (shift x) := by
  cases s with
  | drop x a => rw [shift_append]; exact .drop _ (a+1)
  | cut u t a n h =>
    simp only [shift_append,shift_times]
    apply Step.cut _ _ (a+1) n
    intro i e
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp e
    exact Nat.succ_lt_succ (h _ m)

/-- One additional block leaves a positive last letter above the chosen child. -/
theorem reserve (s : Step y x)
    (base : ∀ i, Tall (shift y ++ [i+1]) α) : Tall (shift x) α := by
  cases s with
  | drop x a => rw [shift_append]; exact base a
  | cut u t a n h =>
    have s := (Step.cut u t a (n+1) h).lifted
    rw [times_next (a::t) (n+1),← List.append_assoc,shift_append] at s
    apply Tall.via s
    simpa only [List.append_assoc,List.singleton_append,shift,List.map_cons] using (base a).extend (shift t)

theorem repeatChild (s : Step y x) (h : Tall (0 :: shift y) α) (n : ℕ) :
    Tall (shift x) (α * (n : O)) := by
  cases n with
  | zero => simp; exact .zero
  | succ n =>
    apply reserve s
    intro i
    induction i with
    | zero =>
      refine Tall.via (Step.cut [] (shift y) 0 n ?_) ?_
      · intro j m; obtain ⟨k,_,rfl⟩ := List.mem_map.mp m; omega
      simpa using (Tall.zero (x:=shift y)).append (h.repeat (n+1))
    | succ i ih => exact Tall.via (by simpa [times] using Step.cut (shift y) [] (i+1) 0 (by simp)) ih

/-- Shift every first letter up by one. At a child we can repeat a whole
shifted word, separated by zeroes. The initial zero treats the empty word. -/
theorem Tall.power (h : Tall x α) (z : Letters) (nz : z ++ shift x ≠ []) :
    Tall (z ++ shift x) (omega0 ^ α) := by
  induction h generalizing z with
  | zero => rw [opow_zero]; exact Tall.one nz
  | via s _ ih =>
    simpa using (Tall.zero (x:=z)).append (repeatChild s (ih [0] (by simp)) 1)
  | @up x y α s _ ih =>
    rw [opow_succ]
    have pos : (0 : O) < omega0 ^ α := opow_pos _ omega0_pos
    refine .lim (isSuccLimit_mul_right pos isSuccLimit_omega0)
      (fun n => omega0 ^ α * (n : O)) ?_ ?_
    · intro b lt
      obtain ⟨c,k,p⟩ := ((isNormal_mul_right pos).lt_iff_exists_lt isSuccLimit_omega0).mp lt
      obtain ⟨n,rfl⟩ := lt_omega0.mp k
      exact ⟨n,p⟩
    intro n
    simpa using (Tall.zero (x:=z)).append (repeatChild s (ih [0] (by simp)) n)
  | @lim x α l f cof _ ih =>
    refine .lim (isSuccLimit_opow one_lt_omega0 l) (fun n => omega0 ^ f n) ?_ (fun n => ih n z nz)
    intro b lt
    obtain ⟨c,k,p⟩ := ((isNormal_opow one_lt_omega0).lt_iff_exists_lt l).mp lt
    obtain ⟨n,q⟩ := cof c k
    exact ⟨n,p.trans ((isNormal_opow one_lt_omega0).strictMono q)⟩
end R5KFairSpan
