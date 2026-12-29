import R5KFairSpanInterval

/-! A sharp ceiling for the projected Step calculus, independent of the
question whether stronger bounds hold in the graph or its numerical game. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairSpan
open R5KFairLevels (O)
open Ordinal
namespace Ceiling

def term (f : Letters → O) (v : Letters) : O := if v = [] then 0 else omega0 ^ f v

noncomputable def run (f : Letters → O) : Letters → Letters → O
  | r, [] => term f r
  | r, 0 :: x => term f r + 1 + run f [] x
  | r, (a+1) :: x => run f (r ++ [a]) x

noncomputable def score : ℕ → Letters → O
  | 0, x => x.length
  | n+1, x => run (score n) [] x

theorem zero (n : ℕ) (x y : Letters) : score n (x ++ 0::y) = score n x + 1 + score n y := by
  cases n with
  | zero => simp [score,add_assoc,add_comm y.length 1,Nat.cast_add]
  | succ n =>
    have eq (r : Letters) : run (score n) r (x ++ 0::y) =
        run (score n) r x + 1 + run (score n) [] y := by
      induction x generalizing r with
      | nil => simp [run]
      | cons i x ih => cases i <;> simp [run,ih,add_assoc]
    exact eq []

theorem last (f : Letters → O) (x : Letters) : ∃ d r,
    ∀ t : Letters, run f [] (x ++ shift t) = d + term f (r ++ t) := by
  suffices h : ∀ (p : Letters), ∃ d r, ∀ t : Letters,
      run f p (x ++ shift t) = d + term f (r ++ t) from h []
  induction x with
  | nil =>
    intro p
    refine ⟨0,p,fun t => ?_⟩
    rw [zero_add,List.nil_append]
    induction t generalizing p with
    | nil => simp [run,shift]
    | cons i t ih =>
      change run f (p ++ [i]) (shift t) = _
      rw [ih,List.append_assoc]; rfl
  | cons i x ih =>
    intro p
    cases i with
    | zero =>
      obtain ⟨d,r,h⟩ := ih []
      exact ⟨term f p + 1 + d,r,fun t => by simp [run,h,add_assoc]⟩
    | succ i => exact ih (p ++ [i])

theorem shifted (n : ℕ) (x : Letters) : score (n+1) (shift x) = term (score n) x := by
  have e (p : Letters) : run (score n) p (shift x) = term (score n) (p ++ x) := by
    induction x generalizing p with
    | nil => simp [shift,run]
    | cons i t ih =>
      change run _ (p ++ [i]) (shift t) = _
      rw [ih,List.append_assoc]; rfl
  exact e []

theorem unshift {x : Letters} (p : ∀ i ∈ x, 0 < i) : ∃ t, x = shift t := by
  refine ⟨x.map Nat.pred,?_⟩
  rw [shift,List.map_map]
  exact (List.map_id x).symm.trans (List.map_congr_left fun i h => (Nat.succ_pred_eq_of_pos (p i h)).symm)

theorem left (n : ℕ) (x y : Letters) : score n y ≤ score n (x ++ y) := by
  induction n generalizing x y with
  | zero => simp [score]
  | succ n ih =>
    induction y using (measure List.length).wf.induction with
    | h y rec =>
      by_cases mem : 0 ∈ y
      · obtain ⟨a,b,rfl⟩ := List.append_of_mem mem
        rw [← List.append_assoc,zero,zero]
        exact add_le_add_left (add_le_add_left (rec a (by change a.length < _; simp)) _) _
      obtain ⟨t,rfl⟩ := unshift (x:=y) (fun i m => Nat.pos_of_ne_zero (fun e => mem (e ▸ m)))
      obtain ⟨d,r,eq⟩ := last (score n) x
      rw [shifted,score,eq]
      apply le_trans _ le_add_self
      cases t with
      | nil => simp [term]
      | cons a t => simpa [term] using opow_le_opow_right omega0_pos (ih r (a :: t))

theorem termLt {f : Letters → O} {x y : Letters} (p : y ≠ []) (l : f x < f y) :
    term f x < term f y := by
  rw [term,term,if_neg p]
  split
  · exact opow_pos _ omega0_pos
  exact (isNormal_opow one_lt_omega0).strictMono l

theorem drop (n a : ℕ) (x : Letters) : score n x < score n (x ++ [a]) := by
  induction n generalizing a x with
  | zero => simp [score]
  | succ n ih =>
    cases a with
    | zero => rw [zero]; exact (Order.lt_succ _).trans_le le_self_add
    | succ a =>
      obtain ⟨d,r,h⟩ := last (score n) x
      have k := h []
      simp [shift] at k
      change run _ _ x < run (score n) [] (x ++ shift [a])
      rw [k,h]
      exact add_lt_add_right (termLt (by simp) (ih a r)) _

theorem many (n k : ℕ) (x t : Letters) : score n (x ++ times (0 :: t) k) =
    score n x + (1 + score n t) * (k : O) := by
  induction k with
  | zero => simp [times]
  | succ k ih =>
    rw [times_next,← List.append_assoc,zero,ih,R5KFairCompile.castNext,Ordinal.mul_succ]
    simp [add_assoc]

theorem cut (a n k : ℕ) (x t : Letters) (cap : a < n) (h : ∀ i ∈ t, a < i) :
    score n (x ++ t ++ times (a :: t) (k+1)) < score n (x ++ t ++ [a+1]) := by
  induction a generalizing n x t with
  | zero =>
    obtain _|n := n
    · omega
    obtain ⟨u,rfl⟩ := unshift h
    obtain ⟨d,r,g⟩ := last (score n) x
    rw [many,shifted,score,score,g]
    rw [show x ++ shift u ++ [0+1] = x ++ shift (u ++ [0]) by rw [List.append_assoc,shift_append]; rfl,
      g,← List.append_assoc,add_assoc]
    apply add_lt_add_right
    have high := drop n 0 (r ++ u)
    let v := score n (r ++ u ++ [0])
    have one : (1 : O) < omega0 ^ v := by
      have b := (isNormal_opow one_lt_omega0).strictMono (bot_le.trans_lt high)
      simpa [v] using b
    have lo {s : Letters} (e : score n s ≤ score n (r++u)) :
        term (score n) s < omega0 ^ v := by
      rw [term]; split
      · exact opow_pos _ omega0_pos
      exact (isNormal_opow one_lt_omega0).strictMono (e.trans_lt high)
    have rep (j : ℕ) : (1 + term (score n) u) * (j : O) < omega0 ^ v := by
      induction j with
      | zero => rw [Nat.cast_zero,mul_zero]; exact opow_pos _ omega0_pos
      | succ j ih =>
        rw [R5KFairCompile.castNext,Ordinal.mul_succ]
        exact isPrincipal_add_omega0_opow _ ih (isPrincipal_add_omega0_opow _ one (lo (left n r u)))
    rw [show term (score n) (r ++ u ++ [0]) = omega0 ^ v by simp [term,v]]
    exact isPrincipal_add_omega0_opow _ (lo le_rfl) (rep _)
  | succ a ih =>
    obtain _|n := n
    · omega
    obtain ⟨u,rfl⟩ := unshift (x:=t) (fun i m => Nat.zero_lt_of_lt (h i m))
    obtain ⟨d,r,g⟩ := last (score n) x
    have low : ∀ i ∈ u, a < i := fun i m => Nat.lt_of_succ_lt_succ (h _ (List.mem_map_of_mem m))
    change score (n+1) (x ++ shift u ++ times (shift (a :: u)) (k+1)) <
      score (n+1) (x ++ shift u ++ shift [a+1])
    rw [← shift_times,List.append_assoc,List.append_assoc x (shift u) _,← shift_append,← shift_append,
      score,score,g,g,← List.append_assoc,← List.append_assoc]
    exact add_lt_add_right (termLt (by simp) (ih n r u (by omega) low)) _

def Fits (n : ℕ) (x : Letters) := ∀ a ∈ x, a ≤ n

theorem shorter {x y : Letters} {n : ℕ} (s : Step y x) (h : Fits n x) :
    Fits n y ∧ score n y < score n x := by
  cases s with
  | drop _ a => exact ⟨fun i m => h i (List.mem_append_left _ m),drop _ _ _⟩
  | cut u t a k e =>
    have cap : a < n := h (a+1) (by simp)
    refine ⟨?_,cut a n k u t cap e⟩
    intro i m
    rcases List.mem_append.mp m with z|z
    · exact h i (List.mem_append_left _ z)
    obtain ⟨v,w,j⟩ := List.mem_flatten.mp z
    obtain rfl := (List.mem_replicate.mp w).2
    rcases List.mem_cons.mp j with rfl|g
    · exact cap.le
    exact h i (by simp [g])

theorem upper {x : Letters} {α : O} {n : ℕ} (h : Tall x α) (m : Fits n x) : α ≤ score n x := by
  induction h with
  | zero => exact bot_le
  | up s _ ih =>
    obtain ⟨f,l⟩ := shorter s m
    exact Order.succ_le_iff.mpr ((ih f).trans_lt l)
  | via s _ ih =>
    obtain ⟨f,l⟩ := shorter s m
    exact (ih f).trans l.le
  | lim _ _ cof _ ih =>
    apply le_of_not_gt; intro l
    obtain ⟨i,b⟩ := cof _ l
    exact b.not_ge (ih i m)

theorem finite (n : ℕ) (x : Letters) : score n x < tower n omega0 := by
  induction n generalizing x with
  | zero => exact natCast_lt_omega0 _
  | succ n ih =>
    have pos : 0 < tower n omega0 := bot_le.trans_lt (ih [])
    have one : (1 : O) < omega0 ^ tower n omega0 := by
      simpa using (isNormal_opow one_lt_omega0).strictMono pos
    induction x using List.reverseRecOn with
    | nil => simp [score,run,term,tower]; exact opow_pos _ omega0_pos
    | append_singleton x a smaller =>
      cases a with
      | zero =>
        rw [zero,show score (n+1) [] = 0 by simp [score,run,term],add_zero]
        exact isPrincipal_add_omega0_opow _ smaller one
      | succ a =>
        obtain ⟨d,r,h⟩ := last (score n) x
        have k := h []
        simp [shift] at k
        rw [score,k] at smaller
        change run (score n) [] (x ++ shift [a]) < _
        rw [h,show term (score n) (r ++ [a]) = omega0 ^ score n (r ++ [a]) by simp [term]]
        exact isPrincipal_add_omega0_opow _ (le_self_add.trans_lt smaller)
          ((isNormal_opow one_lt_omega0).strictMono (ih _))

theorem exactHeight (a n : ℕ) :
    IsGreatest {α : O | Tall (List.replicate (n+1) a) α} (tower a ((n+1 : ℕ) : O)) := by
  have e : score a (List.replicate (n+1) a) = tower a ((n+1 : ℕ) : O) := by
    induction a with
    | zero => simp [score,tower]
    | succ a ih =>
      rw [show List.replicate (n+1) (a+1) = shift (List.replicate (n+1) a) by simp [shift],
        shifted,term,if_neg (by simp),ih,tower]
  exact ⟨tall a n,fun _ h => (upper h (n:=a) (by simp [Fits])).trans_eq e⟩

/-- Only the specific route that estimates Q by one first-letter proof. -/
def Covered (Q : OmegaY.PTO.Gap.Declared.Order) := ∃ (x : Letters) (α : O),
  Fits 4 x ∧ Tall x α ∧ Q.full.otp ≤ omega0 ^ α

theorem coverage (Q : OmegaY.PTO.Gap.Declared.Order) : Covered Q ↔ Q.otp < bound := by
  constructor
  · rintro ⟨x,α,f,t,l⟩
    exact (Q.bound.trans l).trans_lt ((isNormal_opow one_lt_omega0).strictMono
      ((upper t f).trans_lt (finite 4 x)))
  intro l
  obtain ⟨n,k⟩ := cofinal (smallFull l)
  exact ⟨_,_,by simp [Fits],tall 4 n,k.le⟩

#print axioms coverage
#print axioms exactHeight
end Ceiling
end R5KFairSpan
