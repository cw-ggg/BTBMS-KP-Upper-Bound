import R5KFairSpanCut

/-! Lifting the first-letter calculus to the original paid descent on the fair graph. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairSpan
open BTBMS R5KLowerGap R5KLowerRestart R5KLowerRestart.Inner Ordinal
open R5KFairLevels (O Force Valid reset)
open R5KLowerPrice.Bridge (ladder ladder_history ladder_key)
variable {p q : Key} {α β : O}

theorem transport (h : Force p α) (v : Valid q) (l : p ≤ q) : Force q α := by
  rcases l.lt_or_eq with lt|rfl
  · exact ⟨v,fun e i b => h.add e i (reset b h.toValid lt 1)⟩
  exact h

theorem keep {U V : Word} (len : 2 ≤ U.length) (h : Force (Inner.print 0 U) α)
    (g : History 0 (U ++ V)) : Force (Inner.print 0 (U ++ V)) α := by
  cases V with
  | nil => simpa using h
  | cons r t =>
    have l : Inner.print 0 U < Inner.print 0 (U ++ r::t) := by
      simpa only [List.append_nil] using
        (R5KFairLevels.cmp U [] (r::t) (by omega)).mpr rfl
    exact transport h (R5KFairLevels.fromHistory g h l) l.le

/-- The head contributes on the right of every already paid tail. -/
theorem force {U W : Word} {x : Letters} (len : 2 ≤ U.length)
    (h : Force (Inner.print 0 U) α) (pos : 0 < α) (g : History 0 (U ++ W))
    (e : trace W = x) (t : Tall x β) : Force (Inner.print 0 (U ++ W)) (α * omega0 ^ β) := by
  induction t generalizing W with
  | zero => simpa using keep len h g
  | up s _ ih =>
    obtain ⟨V,v,m,l⟩ := realize s len g e
    rw [opow_succ,← mul_assoc]
    exact (ih v m).raise (mul_pos pos (opow_pos _ omega0_pos)) (keep len h g).toValid l
  | via s _ ih =>
    obtain ⟨V,v,m,l⟩ := realize s len g e
    exact transport (ih v m) (keep len h g).toValid l.le
  | @lim x γ l f cof _ ih =>
    refine ⟨(keep len h g).toValid,?_⟩
    intro B o ρ Q s d earn i bad
    apply le_of_not_gt
    intro lt
    have norm := ((isNormal_add_right d).comp (isNormal_mul_right pos)).comp
      (isNormal_opow one_lt_omega0)
    obtain ⟨c,k,r⟩ := (norm.lt_iff_exists_lt l).mp lt
    obtain ⟨n,q⟩ := cof c k
    exact (r.trans (norm.strictMono q)).not_ge ((ih n g e).add earn i bad)

noncomputable def tower : ℕ → O → O
  | 0, x => x
  | n+1, x => omega0 ^ tower n x

theorem tall (a n : ℕ) : Tall (List.replicate (n+1) a) (tower a ((n+1 : ℕ) : O)) := by
  induction a with
  | zero =>
    have h := (Tall.one (x:=[0]) (by simp)).repeat (n+1)
    simpa [tower,times,List.flatten_replicate_singleton] using h
  | succ a ih => simpa [tower,shift] using ih.power [] (by simp [shift])

theorem base (n : ℕ) : ∃ W : Word, ladder (15+n) = ladder 15 ++ W ∧
    trace W = List.replicate n 4 := by
  induction n with
  | zero => exact ⟨[],by simp,rfl⟩
  | succ n ih =>
    obtain ⟨W,e,h⟩ := ih
    refine ⟨W ++ [[(15+n+1,4)]],?_,?_⟩
    · rw [← Nat.add_assoc,R5KFairLevels.ladder_next,e,List.append_assoc]
    rw [trace_append,h,List.replicate_succ']; rfl

theorem stages (n : ℕ) : Force (J (15+(n+1))) (tower 5 ((n+1 : ℕ) : O)) := by
  obtain ⟨W,e,m⟩ := base (n+1)
  have g := ladder_history (15+(n+1))
  have h := R5KFairLevels.one
  rw [← ladder_key] at h ⊢
  rw [e] at g ⊢
  simpa only [tower,one_mul] using force (by simp [ladder]) h one_pos g m (tall 4 n)

#print axioms force
#print axioms stages
end R5KFairSpan
