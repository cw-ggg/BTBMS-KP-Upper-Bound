import R5KFairCheckpointRise
set_option autoImplicit false
noncomputable section
namespace R5KFairCheckpoint
open R5KLowerRestart R5KLowerRestart.Inner R5KFairSpan Ordinal BTBMS
open R5KLowerPrice.Bridge
open R5KFairLevels (O)
variable {k c : ℕ} {U V W : Word} {P Q : Pattern k} {A : Row} {α : O}

/-- The marker of each fresh copy is the shifted boundary of the old pattern. -/
theorem repeatFit (len : U.length = c+1) (q : Q.fits c V) (nz : A ≠ []) (ha : k ≤ head A)
    (n : ℕ) : (copies (join (atom k) Q) n).fits (c+V.length) (blocks (U ++ V) c A n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [blocks_next,← len,List.drop_left]
    refine ⟨_,_,rfl,ih,[_],_,rfl,⟨_,rfl,?_⟩,?_⟩
    · cases A with
      | nil => contradiction
      | cons a t => exact ha
    rw [block_len (by simp; omega),List.length_singleton]
    have ar : c+V.length+n*((U ++ V).length-c)+1 = c+(n+1)*((U ++ V).length-c) := by
      rw [Nat.succ_mul,List.length_append,len]; omega
    rw [ar]
    exact Q.move q le_rfl

theorem blockRise (h : Rise k (join (atom k) Q) α) (pos : 0 < α)
    (s : ∀ n, Below P (join Q (copies (join (atom k) Q) (n+1)))) : Rise k P (α * omega0) := by
  refine .lim (isSuccLimit_mul_right pos isSuccLimit_omega0)
    (fun n => α * ((n+1 : ℕ) : O)) ?_ ?_
  · intro x lt
    obtain ⟨z,l,b⟩ := ((isNormal_mul_right pos).lt_iff_exists_lt isSuccLimit_omega0).mp lt
    obtain ⟨n,rfl⟩ := lt_omega0.mp l
    exact ⟨n,b.trans ((isNormal_mul_right pos).strictMono (Nat.cast_lt.mpr (Nat.lt_succ_self n)))⟩
  intro n
  apply Rise.via (s n)
  simpa using (Rise.zero (P:=Q)).add (h.many (n+1))

theorem cheaperFirst (len : 0 < U.length) {p a b : ℕ} (lt : a < b) (R S : Row) (T : Word) :
    Inner.print 0 (U ++ ((p,a)::R)::T) < Inner.print 0 (U ++ [(p,b)::S]) := by
  induction b,lt using Nat.le_induction generalizing S with
  | base => exact R5KFairLevels.cheaper len _ _ _ _ _
  | succ b _ ih => exact (ih []).trans (R5KFairLevels.cheaper len _ _ [] S [])

variable {X Y : Pattern (k+1)}
abbrev down (X : Pattern (k+1)) : Pattern k := weaken X (Nat.le_succ k)

theorem copyStep (s : Next X Y) (n : ℕ) :
    Below (down X) (join (down Y) (copies (join (atom k) (down Y)) (n+1))) := by
  intro U W c len pos x g
  obtain ⟨V,R,q,hi,h,le⟩ := s len pos x g
  obtain ⟨A,B,b,low,lt,src⟩ := pivot len pos (Y.high q) hi h
  let D := A ++ [(c,k)]
  have hd : head D = k := by
    cases A with
    | nil => rfl
    | cons a t => exact low a List.mem_cons_self
  have cut : History 0 (U ++ V ++ blocks (U ++ V) c D (n+1)) :=
    .cut src (by simp; omega) lt (fun i m => (low i m).le) (by omega)
  refine ⟨V ++ blocks (U ++ V) c D (n+1),⟨_,_,rfl,q,repeatFit len (Q:=down Y) q
    (by simp [D]) hd.ge _⟩,by rwa [← List.append_assoc],?_⟩
  rw [← List.append_assoc]
  apply le_trans _ le
  have t := trace_blocks (T:=V) len (Q:=D) (by simp [D]) (n+1)
  rw [hd,times,List.replicate_succ,List.flatten_cons,List.cons_append] at t
  obtain ⟨L,T,e,m⟩ := first t
  rw [e] at cut ⊢
  obtain ⟨S,a⟩ := raw h (by simp; omega)
  obtain ⟨F,d⟩ := raw (erase (T:=T) (by simpa using cut : History 0 (U ++ V ++ [L] ++ T))
    (by simp; omega)) (by simp; omega)
  rw [m] at d
  rw [a,d]
  exact (cheaperFirst (by simp; omega) hi F S T).le

/-- An actual cut across the entire child supplies one exponential. -/
theorem Rise.power (h : Rise (k+1) X α) (pos : 0 < α) : Rise k (down X) (omega0 ^ α) := by
  induction h with
  | zero => exact (lt_irrefl _ pos).elim
  | @up X Y β s _ ih =>
    rw [opow_succ]
    refine blockRise ?_ (opow_pos _ omega0_pos) (copyStep s)
    rcases eq_or_lt_of_le (show (0 : O) ≤ β from bot_le) with e|p
    · rw [← e,opow_zero]; exact .via (tail _ _) (unitRise k)
    simpa using (Rise.zero (P:=atom k)).add (ih p)
  | via s _ ih => exact .via (fun len cap x g => s len cap x g) (ih pos)
  | @lim X γ l f cof _ ih =>
    obtain ⟨m,e⟩ := cof 0 pos
    refine .lim (isSuccLimit_opow one_lt_omega0 l)
      (fun n => omega0 ^ f (if 0 < f n then n else m)) ?_ ?_
    · intro x lt
      obtain ⟨z,a,b⟩ := ((isNormal_opow one_lt_omega0).lt_iff_exists_lt l).mp lt
      obtain ⟨n,q⟩ := cof z a
      refine ⟨n,?_⟩
      rw [if_pos (show 0 < f n from bot_le.trans_lt q)]
      exact b.trans ((isNormal_opow one_lt_omega0).strictMono q)
    intro n
    exact ih _ (by split <;> assumption)
end R5KFairCheckpoint
