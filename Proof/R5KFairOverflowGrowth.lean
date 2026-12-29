import R5KFairOverflow
set_option autoImplicit false
noncomputable section
namespace R5KFairOverflow
open R5KLowerRestart R5KLowerRestart.Inner Ordinal BTBMS
open R5KFairSpan (trace head erase)
open R5KFairLevels (O)
open R5KFairCheckpoint (Pattern Rise)

namespace Deep
abbrev Clear (k c : ℕ) (U : Word) := ∀ i ∈ trace (U.drop (c+1)), k ≤ i
variable {k c t : ℕ}

theorem clear {U : Word} (len : U.length = t+1) : Clear k t U := by
  simp [Clear,← len,trace]

def whole (F : Forest k) : Pattern k where
  fits t W := F.fits t t W
  high f := F.high f
  move := by
    intro t W b d f a
    have e := F.move (d:=d) f a
    rwa [QB.shift,if_pos a] at e

variable {F G : Forest k} {α β : O}

def Reserve (P Q : Forest k) := ∀ {U W : Word} {c t : ℕ}, U.length = t+1 → 0 < t → c ≤ t → Clear k c U →
    P.fits c t W → History 0 (U ++ W) → ∃ V R, Q.fits c t V ∧ Root k c R ∧
      History 0 (U ++ V ++ [R]) ∧ Inner.print 0 (U ++ V ++ [R]) ≤ Inner.print 0 (U ++ W)

def Step (P Q : Forest k) := ∀ {U W : Word} {c t : ℕ}, U.length = t+1 → 0 < t → c ≤ t → Clear k c U →
    P.fits c t W → History 0 (U ++ W) → ∃ V, Q.fits c t V ∧
      History 0 (U ++ V) ∧ Inner.print 0 (U ++ V) ≤ Inner.print 0 (U ++ W)

inductive Growth : Forest k → O → Prop where
  | zero {P : Forest k} : Growth P 0
  | up {P Q : Forest k} {α : O} : Reserve P Q → Growth Q α → Growth P (Order.succ α)
  | lim {P : Forest k} {α : O} (l : Order.IsSuccLimit α) (f : ℕ → O) (cof : ∀ β < α, ∃ n, β < f n)
      (points : ∀ n, Growth P (f n)) : Growth P α
  | via {P Q : Forest k} {α : O} : Step P Q → Growth Q α → Growth P α

theorem Growth.rise (h : Growth F α) : Rise k (whole F) α := by
  induction h with
  | zero => exact .zero
  | lim l f cof _ ih => exact .lim l f cof ih
  | up s _ ih =>
    apply Rise.up _ ih
    rintro U W t len pos f g
    obtain ⟨V,R,v,r,a,b⟩ := s len pos le_rfl (clear len) f g
    exact ⟨V,R,v,r.high,a,b⟩
  | via s _ ih =>
    apply Rise.via _ ih
    rintro U W t len pos f g
    obtain ⟨V,v,a,b⟩ := s len pos le_rfl (clear len) f g
    exact ⟨V,v,a,b⟩

variable {X Y : Forest k}
theorem Reserve.left (s : Reserve X Y) (T : Forest k) : Reserve (append T X) (append T Y) := by
  rintro U W c t len pos le hi ⟨V,X,rfl,u,p⟩ g
  rw [← List.append_assoc] at g ⊢
  obtain ⟨Y,R,q,a,h,l⟩ := s (by simp; omega) (by omega) (by omega) (by
    rw [Clear,List.drop_append_of_le_length (by omega : c+1 ≤ U.length),R5KFairSpan.trace_append]
    exact fun i m => (List.mem_append.mp m).elim (hi i) (T.high u i)) p g
  exact ⟨V ++ Y,R,⟨_,_,rfl,u,q⟩,a,by rwa [← List.append_assoc],by rwa [← List.append_assoc]⟩

theorem Step.left (s : Step X Y) (T : Forest k) : Step (append T X) (append T Y) := by
  rintro U W c t len pos le hi ⟨V,X,rfl,u,p⟩ g
  rw [← List.append_assoc] at g ⊢
  obtain ⟨Y,q,h,l⟩ := s (by simp; omega) (by omega) (by omega) (by
    rw [Clear,List.drop_append_of_le_length (by omega : c+1 ≤ U.length),R5KFairSpan.trace_append]
    exact fun i m => (List.mem_append.mp m).elim (hi i) (T.high u i)) p g
  exact ⟨V ++ Y,⟨_,_,rfl,u,q⟩,by rwa [← List.append_assoc],by rwa [← List.append_assoc]⟩

theorem tail (X Y : Forest k) : Step (append X Y) X := by
  rintro U W c t len pos le hi ⟨V,T,rfl,p,_⟩ g
  rw [← List.append_assoc] at g ⊢
  refine ⟨_,p,erase g (by simp; omega),?_⟩
  cases T with
  | nil => simp
  | cons r t =>
    exact le_of_lt (by simpa only [List.append_nil] using
      (R5KFairLevels.cmp (U ++ V) [] (r::t) (by simp; omega)).mpr rfl)

theorem Growth.add (p : Growth X α) (q : Growth Y β) : Growth (append X Y) (α + β) := by
  induction q with
  | zero => rw [add_zero]; exact .via (tail _ _) p
  | up s _ ih =>
    rw [show ∀ b : O, α + Order.succ b = Order.succ (α + b) from fun b => (add_assoc α b 1).symm]
    exact .up (s.left X) ih
  | via s _ ih => exact .via (s.left X) ih
  | @lim v γ l f cof _ ih =>
    refine .lim (isSuccLimit_add _ l) (fun n => α + f n) ?_ ih
    intro b lt
    obtain ⟨c,a,e⟩ := ((isNormal_add_right α).lt_iff_exists_lt l).mp lt
    obtain ⟨n,b'⟩ := cof c a
    exact ⟨n,e.trans ((isNormal_add_right α).strictMono b')⟩

theorem Growth.many (p : Growth F α) (n : ℕ) : Growth (repeatF F n) (α * ((n+1 : ℕ) : O)) := by
  induction n with
  | zero => simpa [repeatF] using p
  | succ n ih => rw [R5KFairCompile.castNext (n+1),Ordinal.mul_succ]; exact ih.add p

theorem ofHeight (h : Height F α) : Growth F α := by
  induction h with
  | zero => exact .zero
  | up s _ ih => exact .up (fun len pos le _ => s len pos le) ih
  | via s _ ih => exact .via (fun len pos le _ => s len pos le) ih
  | lim l f cof _ ih => exact .lim l f cof ih

end Deep
end R5KFairOverflow
