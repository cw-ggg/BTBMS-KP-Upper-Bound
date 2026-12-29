import R5KFairOverflowInterval
set_option autoImplicit false
noncomputable section
namespace R5KFairOverflow
open R5KLowerRestart R5KLowerRestart.Inner Ordinal BTBMS
open R5KLowerGap (J)
open R5KLowerPrice.Bridge (ladder ladder_key ladder_history)
open R5KFairSpan (tower)
open R5KFairCheckpoint (Rise Pattern down atom join blockRise copyStep)
open R5KFairLevels (O Force ladder_next)

variable {α β : O} {b n k : ℕ}

/-- The first head points to the previous column. All remaining entries are retained. -/
theorem chainFit (k c n : ℕ) (f : ℕ → Row) : (chain k n).fits c c
    ((List.range n).map fun i => (c+i,k+1)::f i) := by
  induction n generalizing c f with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map]
    refine ⟨_,_,rfl,⟨[],f 0,by simp [Low],rfl⟩,?_⟩
    simpa [Function.comp_def,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      ih (c+1) (fun i => f (i+1))

def anchor (k : ℕ) : Pattern (k+1) where
  fits _ W := ∃ p B, W = [(p,k+2)::B]
  high := by
    rintro _ _ ⟨p,B,rfl⟩ i h
    obtain rfl := List.mem_singleton.mp h
    exact Nat.le_succ _
  move := by
    rintro c W b d ⟨p,B,rfl⟩ _
    exact ⟨QB.shift b d p,push b d B,rfl⟩

theorem anchorRise (k : ℕ) : Rise k (down (anchor k)) eps := by
  refine .lim lim (fun n => tower (n+1) 0) ?_ ?_
  · intro x l
    obtain ⟨n,a⟩ := lt_nfp_iff.mp l
    rw [← iter] at a
    exact ⟨n,a.trans (increasing (Nat.lt_succ_self _))⟩
  intro n
  apply Rise.via _ (chainHeight k (n+1)).rise
  rintro U W c len pos ⟨p,B,rfl⟩ g
  obtain ⟨_,e⟩ := R5KFairSpan.raw g (by omega)
  have eq := (Prod.mk.inj (List.cons.inj e).1).1
  have pc : p = c := by omega
  rw [pc] at g ⊢
  have cut := R5KFairLevels.copyHistory len pos g n
  unfold R5KFairLevels.copies at cut
  refine ⟨_,⟨c,le_rfl,chainFit k c (n+1) (fun i => push c (i+1) (scan (U.getD c []) [(c,k+1)]))⟩,cut,?_⟩
  rw [List.range_succ_eq_map,List.map_cons]
  exact (R5KFairLevels.cheaper (by omega) c (k+1) _ _ _).le

/-- Preserve a nonzero left contribution throughout the exponentiation. -/
theorem anchored {A X : Pattern (k+1)} (a : Rise k (down A) β) (p : 0 < β)
    (r : Rise (k+1) X α) : Rise k (down (join A X)) (β * omega0 ^ α) := by
  induction r with
  | zero => rw [opow_zero,mul_one]; exact .via (R5KFairCheckpoint.tail _ _) a
  | @up X Y γ s _ ih =>
    rw [opow_succ,← mul_assoc]
    exact blockRise (by simpa using (Rise.zero (P:=atom k)).add ih)
      (mul_pos p (opow_pos _ omega0_pos)) (copyStep (s.left A))
  | via s _ ih => exact .via (fun len cap x g => s.left A len cap x g) ih
  | @lim X γ l f cof _ ih =>
    refine .lim (isSuccLimit_mul_right p (isSuccLimit_opow one_lt_omega0 l))
      (fun n => β * omega0 ^ f n) ?_ ih
    intro x lt
    have norm := (isNormal_mul_right p).comp (isNormal_opow one_lt_omega0)
    obtain ⟨z,u,v⟩ := (norm.lt_iff_exists_lt l).mp lt
    obtain ⟨n,q⟩ := cof z u
    exact ⟨n,v.trans (norm.strictMono q)⟩

theorem epsPos : 0 < eps := omega0_pos.trans omegaLt

noncomputable def height (n : ℕ) : O := tower 3 (eps * omega0 ^ tower n 0)
noncomputable def bound : O := tower 3 (eps * eps)

theorem scaleHeight (h : Force (J b) α) (l : 0 < α) (n : ℕ) :
    Force (J (b+1+n)) (α * height n) := by
  obtain ⟨W,e,m⟩ := fit (b+1) n
  rw [ladder_next,List.append_assoc] at e
  have g := ladder_history (b+1+n)
  rw [← ladder_key] at h ⊢
  rw [e] at g ⊢
  have r := anchored (anchorRise 2) epsPos (chainHeight 3 n).rise
  have a := (r.power (mul_pos epsPos (opow_pos _ omega0_pos))).power (opow_pos _ omega0_pos)
  refine a.real (by simp [ladder]) (Nat.succ_pos b) ?_ g h l
  exact ⟨[[(b+1,4)]],W,rfl,⟨_,[],rfl⟩,⟨_,le_rfl,m⟩⟩

theorem forceHeight (n : ℕ) : Force (J (16+n)) (height n) := by
  simpa only [one_mul] using scaleHeight R5KFairLevels.one one_pos n

theorem scaleEps (h : Force (J b) α) (l : 0 < α) : Force (J (b+1)) (α * eps) := by
  have m := scaleHeight h l 0
  simpa only [height,tower,opow_zero,mul_one,fixed] using m

theorem forceEps : Force (J 16) eps := by
  simpa only [one_mul] using scaleEps R5KFairLevels.one one_pos

theorem cofinalHeight (l : α < bound) : ∃ n, α < height n := by
  have norm := (R5KFairSpan.continuous 3).comp (isNormal_mul_right epsPos)
  obtain ⟨x,a,d⟩ := (norm.lt_iff_exists_lt lim).mp l
  obtain ⟨n,q⟩ := lt_nfp_iff.mp a
  rw [← iter] at q
  exact ⟨n,d.trans (norm.strictMono (q.trans (increasing (Nat.lt_succ_self _))))⟩

theorem heightLt (n : ℕ) : height n < bound :=
  ((R5KFairSpan.continuous 3).comp (isNormal_mul_right epsPos)).strictMono (towerLt (n+1))

theorem epsLt : eps < bound := by
  simpa only [height,tower,opow_zero,mul_one,fixed] using heightLt 0

theorem boundLim : Order.IsSuccLimit bound := by
  refine Ordinal.isSuccLimit_iff.mpr ⟨(epsPos.trans epsLt).ne',Order.isSuccPrelimit_iff_succ_lt.mpr ?_⟩
  intro x lt
  obtain ⟨n,h⟩ := cofinalHeight lt
  exact (Order.succ_le_iff.mpr h).trans_lt (heightLt n)

theorem boundClosed (l : α < bound) (h : β < bound) : α + β < bound :=
  isPrincipal_add_omega0_opow (tower 2 (eps*eps)) l h

theorem topHeight (h : Force (J b) α) (p : 0 < α) : Force R5KLowerGap.top (α * bound) := by
  apply R5KFairLevels.limit ⟨.initial,(R5KLowerGap.between 14).2.le⟩ (fun n => J (b+1+n))
    (fun n => α * height n) (fun _ => (R5KLowerGap.between _).2) (scaleHeight h p)
  intro d x l
  have norm := (isNormal_add_right d).comp (isNormal_mul_right p)
  obtain ⟨z,a,w⟩ := (norm.lt_iff_exists_lt boundLim).mp l
  obtain ⟨n,q⟩ := cofinalHeight a
  exact ⟨n,w.trans (norm.strictMono q)⟩

#print axioms forceEps
#print axioms topHeight
end R5KFairOverflow
