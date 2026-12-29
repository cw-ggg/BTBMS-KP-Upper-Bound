import R5KNextFixedSeries
set_option autoImplicit false
noncomputable section
namespace R5KNextFixed
open R5KLowerRestart R5KLowerRestart.Inner R5KLowerGap R5KVarySeed Ordinal BTBMS
open R5KFairLevels (O)
open R5KFairOverflow.Deep (clear)
open Game (Force)

variable {i j k t : ℕ} {p q : Key} {α β : O} {P : Family k} {W U : Word}

/-- 上端印键和保留前缀均固定。字母表只要求可任意加宽。 -/
def Ready (P : Family k) (t : ℕ) (p q : Key) := ∀ m, ∃ i ≥ m, ∃ U W : Word,
  U.length = t+1 ∧ (P.atSize i).fits t t W ∧ History i (U ++ W) ∧
  Inner.print i U = p ∧ Inner.print i (U ++ W) = q

theorem ready (len : U.length = t+1)
    (hist : History i (U ++ W)) (s : ∀ ⦃j⦄, i ≤ j → (P.atSize j).fits t t (widen i j W)) :
    Ready P t (Inner.print i U) (Inner.print i (U ++ W)) := by
  intro m
  have h : i ≤ i+m := by omega
  have a := history_map h hist
  have b := printed h (U ++ W)
  rw [widen,List.map_append] at a b
  exact ⟨_,by omega,widen i (i+m) U,widen i (i+m) W,by simpa [widen] using len,s h,a,printed h U,b⟩

theorem Ready.valid (r : Ready P t p q) (pt : 0 < t) (lo : J 0 ≤ p) :
    p ≤ q ∧ ∃ i, Certificate i q := by
  obtain ⟨i,_,U,W,len,_,g,rfl,rfl⟩ := r 0
  have l := prefix_le i (U:=U) (by omega) W
  exact ⟨l,i,.history g (scopeKey _ _) ((show relKey 0 (price 0 4) ≤ J 0 by decide +kernel).trans (lo.trans l))⟩

variable {Q : Family k}
theorem Ready.move (r : Ready P t p q) (pt : 0 < t) (s : Move P Q) :
    ∃ u ≤ q, Ready Q t p u := by
  obtain ⟨m,f⟩ := s
  obtain ⟨a,h⟩ := Q.stable
  obtain ⟨i,l,U,W,len,fit,g,rfl,rfl⟩ := r (m+a)
  obtain ⟨V,v,b,w⟩ := f i (by omega) len pt le_rfl (clear len) fit g
  exact ⟨_,w,ready len b (fun _ e => h (by omega) e v)⟩

theorem Ready.save (r : Ready P t p q) (pt : 0 < t) (s : Save P Q) :
    ∃ u < q, Ready Q t p u := by
  obtain ⟨m,f⟩ := s
  obtain ⟨a,h⟩ := Q.stable
  obtain ⟨i,l,U,W,len,fit,g,rfl,rfl⟩ := r (m+a)
  obtain ⟨V,R,v,_,b,w⟩ := f i (by omega) len pt le_rfl (clear len) fit g
  have u := History.drop b (by simp; omega)
  exact ⟨_,(extend i (by simp; omega) R []).trans_le w,ready len u (fun _ e => h (by omega) e v)⟩

theorem ladderReady (n : ℕ) : Ready (peak 0 3) (n+1) (J n) (J (n+1)) := by
  intro m
  have g := ladder_history m (n+1)
  rw [ladder_next] at g
  exact ⟨m,le_rfl,ladder m n,[[(n+1,m+4)]],by simp [ladder],⟨rfl,Nat.zero_le _,[],rfl⟩,
    g,ladder_key m n,by rw [← ladder_next,ladder_key]⟩

theorem Flex.force (g : Flex P β) (r : Ready P t p q) (pt : 0 < t)
    (h : Force p α) (pos : 0 < α) : Force q (α * omega0 ^ β) := by
  have valid {X : Family k} {u : Key} (a : Ready X t p u) : p ≤ u ∧ Game.Valid u := by
    obtain ⟨l,c⟩ := a.valid pt ((prices.monotone (Nat.zero_le _)).trans h.floor)
    exact ⟨l,c,h.floor.trans l⟩
  induction g generalizing q with
  | zero => simpa only [opow_zero,mul_one] using Game.transport h (valid r).2 (valid r).1
  | up s _ ih =>
    obtain ⟨u,l,v⟩ := r.save pt s
    rw [opow_succ,← mul_assoc]
    exact (ih v).raise (mul_pos pos (opow_pos _ omega0_pos)) (valid r).2 l
  | via s _ ih =>
    obtain ⟨u,l,v⟩ := r.move pt s
    exact Game.transport (ih v) (valid r).2 l
  | lim l f cf _ ih =>
    refine ⟨(valid r).2,?_⟩
    intro B o ρ Q s d earn u bad
    apply le_of_not_gt
    intro low
    have norm := ((isNormal_add_right d).comp (isNormal_mul_right pos)).comp
      (isNormal_opow one_lt_omega0)
    obtain ⟨a,v,b⟩ := (norm.lt_iff_exists_lt l).mp low
    obtain ⟨n,w⟩ := cf a v
    exact (b.trans (norm.strictMono w)).not_ge ((ih n r).add earn u bad)

theorem scale {b : ℕ} (h : Force (J b) α) (pos : 0 < α) : Force (J (b+1)) (α * Z 3) := by
  have a := (series 3 0).force (ladderReady b) (Nat.succ_pos _) h pos
  rw [fixed] at a
  simpa using a

theorem force16 : Force (J 16) (Z 3) := by simpa using scale Game.one one_pos

#print axioms force16
end R5KNextFixed
