import R5KFairSpan
set_option autoImplicit false
noncomputable section
namespace R5KFairCheckpoint
open R5KLowerRestart R5KLowerRestart.Inner R5KFairSpan Ordinal
open R5KFairLevels (O Force)

/-- The first argument is the index of the last column before the block. -/
structure Pattern (k : ℕ) where
  fits : ℕ → Word → Prop
  high : ∀ {c W}, fits c W → ∀ i ∈ trace W, k ≤ i
  move : ∀ {c W b d}, fits c W → b ≤ c → fits (c+d) (W.map (push b d))

variable {k j c : ℕ} {P Q : Pattern k} {α β : O}

def join (P Q : Pattern k) : Pattern k where
  fits c W := ∃ V T, W = V ++ T ∧ P.fits c V ∧ Q.fits (c+V.length) T
  high := by
    rintro _ _ ⟨V,T,rfl,p,q⟩ i h
    rw [trace_append] at h
    exact (List.mem_append.mp h).elim (P.high p i) (Q.high q i)
  move := by
    rintro c _ b d ⟨V,T,rfl,p,q⟩ le
    refine ⟨_,_,List.map_append,P.move p le,?_⟩
    rw [List.length_map,show c+d+V.length=c+V.length+d by omega]
    exact Q.move q (by omega)

def atom (k : ℕ) : Pattern k where
  fits _ W := ∃ R, W = [R] ∧ k ≤ head R
  high := by rintro c W ⟨R,rfl,h⟩ i m; obtain rfl := List.mem_singleton.mp m; exact h
  move := by rintro c W b d ⟨R,rfl,h⟩ _; exact ⟨_,rfl,by rwa [head_push]⟩

def weaken (P : Pattern k) (h : j ≤ k) : Pattern j where
  fits := P.fits
  high p i m := h.trans (P.high p i m)
  move := P.move

noncomputable def copies (P : Pattern k) : ℕ → Pattern k
  | 0 => ⟨fun _ W => W = [],by rintro _ _ rfl; simp [trace],by rintro _ _ _ _ rfl _; rfl⟩
  | n+1 => join (copies P n) P

/-- In addition to a cheaper child, keep a last column for the next lifting. -/
def Next (P Q : Pattern k) := ∀ {U W : Word} {c : ℕ}, U.length = c+1 → 0 < c →
    P.fits c W → History 0 (U ++ W) → ∃ V R, Q.fits c V ∧ k ≤ head R ∧
      History 0 (U ++ V ++ [R]) ∧ Inner.print 0 (U ++ V ++ [R]) ≤ Inner.print 0 (U ++ W)

def Below (P Q : Pattern k) := ∀ {U W : Word} {c : ℕ}, U.length = c+1 → 0 < c →
    P.fits c W → History 0 (U ++ W) → ∃ V, Q.fits c V ∧
      History 0 (U ++ V) ∧ Inner.print 0 (U ++ V) ≤ Inner.print 0 (U ++ W)

inductive Rise (k : ℕ) : Pattern k → O → Prop where
  | zero {P : Pattern k} : Rise k P 0
  | up {P Q : Pattern k} {α : O} : Next P Q → Rise k Q α → Rise k P (Order.succ α)
  | lim {P : Pattern k} {α : O} (l : Order.IsSuccLimit α) (f : ℕ → O) (cof : ∀ β < α, ∃ n, β < f n)
      (points : ∀ n, Rise k P (f n)) : Rise k P α
  | via {P Q : Pattern k} {α : O} : Below P Q → Rise k Q α → Rise k P α

theorem Next.left (s : Next P Q) (T : Pattern k) : Next (join T P) (join T Q) := by
  rintro U W c len pos ⟨V,X,rfl,t,p⟩ g
  rw [← List.append_assoc] at g ⊢
  obtain ⟨Y,R,q,a,h,l⟩ := s (by simp; omega) (by omega) p g
  exact ⟨V ++ Y,R,⟨_,_,rfl,t,q⟩,a,by rwa [← List.append_assoc],by rwa [← List.append_assoc]⟩

theorem Below.left (s : Below P Q) (T : Pattern k) : Below (join T P) (join T Q) := by
  rintro U W c len pos ⟨V,X,rfl,t,p⟩ g
  rw [← List.append_assoc] at g ⊢
  obtain ⟨Y,q,h,l⟩ := s (by simp; omega) (by omega) p g
  exact ⟨V ++ Y,⟨_,_,rfl,t,q⟩,by rwa [← List.append_assoc],by rwa [← List.append_assoc]⟩

theorem tail (P Q : Pattern k) : Below (join P Q) P := by
  rintro U W c len pos ⟨V,T,rfl,p,_⟩ g
  rw [← List.append_assoc] at g ⊢
  refine ⟨_,p,erase g (by simp; omega),?_⟩
  cases T with
  | nil => simp
  | cons r t =>
    exact le_of_lt (by simpa only [List.append_nil] using
      (R5KFairLevels.cmp (U ++ V) [] (r::t) (by simp; omega)).mpr rfl)

theorem Rise.add (p : Rise k P α) (q : Rise k Q β) : Rise k (join P Q) (α + β) := by
  induction q with
  | zero => rw [add_zero]; exact .via (tail _ _) p
  | up s _ ih =>
    rw [show ∀ b : O, α + Order.succ b = Order.succ (α + b) from fun b => (add_assoc α b 1).symm]
    exact .up (s.left P) ih
  | via s _ ih => exact .via (s.left P) ih
  | @lim v γ l f cof _ ih =>
    refine .lim (isSuccLimit_add _ l) (fun n => α + f n) ?_ ih
    intro b lt
    obtain ⟨c,a,e⟩ := ((isNormal_add_right α).lt_iff_exists_lt l).mp lt
    obtain ⟨n,b'⟩ := cof c a
    exact ⟨n,e.trans ((isNormal_add_right α).strictMono b')⟩

theorem Rise.many (p : Rise k P α) (n : ℕ) : Rise k (copies P n) (α * (n : O)) := by
  induction n with
  | zero => simp; exact .zero
  | succ n ih => rw [R5KFairCompile.castNext,Ordinal.mul_succ]; exact ih.add p

theorem unitRise (k : ℕ) : Rise k (atom k) 1 := by
  rw [← show Order.succ (0 : O) = 1 from zero_add _]
  apply Rise.up (Q:=copies (atom k) 0) _ .zero
  rintro U W c len pos ⟨R,rfl,h⟩ g
  exact ⟨[],R,rfl,h,by simpa,by simp⟩

theorem Rise.real {U W : Word} {d : O} (r : Rise k P α) (len : U.length = c+1) (pos : 0 < c)
    (p : P.fits c W) (g : History 0 (U ++ W)) (h : Force (Inner.print 0 U) d) (lt : 0 < d) :
    Force (Inner.print 0 (U ++ W)) (d * omega0 ^ α) := by
  induction r generalizing W with
  | zero => simpa using keep (by omega) h g
  | up s _ ih =>
    obtain ⟨V,R,q,_,a,b⟩ := s len pos p g
    have m : 2 ≤ (U ++ V).length := by simp; omega
    rw [opow_succ,← mul_assoc]
    exact (ih q (.drop a m)).raise (mul_pos lt (opow_pos _ omega0_pos))
      (keep (by omega) h g).toValid ((R5KFairLevels.extend (by omega) R).trans_le b)
  | via s _ ih =>
    obtain ⟨V,q,a,b⟩ := s len pos p g
    exact transport (ih q a) (keep (by omega) h g).toValid b
  | @lim _ _ l f cof _ ih =>
    refine ⟨(keep (by omega) h g).toValid,?_⟩
    intro B o ρ Q s e earn i bad
    apply le_of_not_gt
    intro low
    have norm := ((isNormal_add_right e).comp (isNormal_mul_right lt)).comp
      (isNormal_opow one_lt_omega0)
    obtain ⟨x,a,b⟩ := (norm.lt_iff_exists_lt l).mp low
    obtain ⟨n,q⟩ := cof x a
    exact (b.trans (norm.strictMono q)).not_ge ((ih n p g).add earn i bad)
end R5KFairCheckpoint
