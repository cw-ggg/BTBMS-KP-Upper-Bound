import R5KFairCheckpointCopy
set_option autoImplicit false
noncomputable section
namespace R5KFairCheckpoint
open R5KLowerRestart R5KLowerRestart.Inner R5KFairSpan Ordinal BTBMS
open R5KLowerPrice.Bridge
open R5KFairLevels (O)
variable {c : ℕ} {U : Word} {P : Pattern 3} {α : O}

/-- A two-head marker points back to the column immediately before P. -/
def mark (P : Pattern 3) : Pattern 3 where
  fits c W := ∃ V p, W = V ++ [[(p,3),(c,4)]] ∧ P.fits c V
  high := by
    rintro c W ⟨V,p,rfl,q⟩ i h
    rw [trace_append] at h
    rcases List.mem_append.mp h with m|m
    · exact P.high q i m
    obtain rfl := List.mem_singleton.mp m; exact le_rfl
  move := by
    rintro c W b d ⟨V,p,rfl,q⟩ le
    refine ⟨_,QB.shift b d p,?_,P.move q le⟩
    simp [push,QB.shift,le]

theorem cheaperSecond (len : 0 < U.length) (p c : ℕ) (R : Row) (T : Word) :
    Inner.print 0 (U ++ ((p,3)::(c,3)::R)::T) < Inner.print 0 (U ++ [[(p,3),(c,4)]]) := by
  apply (R5KFairLevels.cmp _ _ _ len).mpr
  simp [R5KFairLevels.lines,Tree.cmpCols,Tree.cmpCol,Tree.cmp_self,keyLabelCmp,
    R5KFairLevels.letterCmp]

theorem markRise (r : Rise 3 P α) (pos : 0 < α) : Rise 3 (mark P) (α * omega0) := by
  refine blockRise (Q:=P) (by simpa using (Rise.zero (P:=atom 3)).add r) pos ?_
  rintro n U W c len cap ⟨V,p,rfl,q⟩ src
  rw [← List.append_assoc] at src ⊢
  let D : Row := [(p,3),(c,3)]
  have g : History 0 (U ++ V ++ blocks (U ++ V) c D (n+1)) :=
    .cut (P:=[(p,3)]) (B:=[]) (a:=4) src (by simp; omega) (by decide) (by simp) (by omega)
  refine ⟨V ++ blocks (U ++ V) c D (n+1),⟨_,_,rfl,q,repeatFit len q (by simp [D])
    (show 3 ≤ head D from le_rfl) _⟩,by rwa [← List.append_assoc],?_⟩
  rw [← List.append_assoc,blocks,List.range_succ_eq_map,List.flatMap_cons,Nat.zero_mul,
    show push c 0 D = D by simp [push,QB.shift]]
  exact (cheaperSecond (by simp; omega) _ _ _ _).le

noncomputable def marked : ℕ → Pattern 3
  | 0 => atom 3
  | n+1 => mark (marked n)

theorem markedRise (n : ℕ) : Rise 3 (marked n) (omega0 ^ (n : O)) := by
  induction n with
  | zero => simpa [marked] using unitRise 3
  | succ n ih =>
    rw [R5KFairCompile.castNext,opow_succ]
    exact markRise ih (opow_pos _ omega0_pos)

def pair : Pattern 3 where
  fits c W := W = [[(c,4)],[(c+1,4)]]
  high := by rintro c _ rfl i m; simp [trace,head] at m; omega
  move := by
    rintro c _ b d rfl le
    simp [push,QB.shift,le,show b ≤ c+1 by omega,show c+1+d=c+d+1 by omega]

theorem markedFit (c n : ℕ) : (marked n).fits c
    ([(c,4)] :: (List.range n).map (R5KFairLevels.row c)) := by
  induction n with
  | zero => exact ⟨_,rfl,show 3 ≤ 4 by decide⟩
  | succ n ih =>
    rw [List.range_succ,List.map_append]
    exact ⟨_,_,rfl,ih⟩

theorem pairRise : Rise 3 pair (omega0 ^ omega0) := by
  refine .lim (isSuccLimit_opow one_lt_omega0 isSuccLimit_omega0)
    (fun n => omega0 ^ ((n+1 : ℕ) : O)) ?_ ?_
  · intro x l
    obtain ⟨z,a,b⟩ := ((isNormal_opow one_lt_omega0).lt_iff_exists_lt isSuccLimit_omega0).mp l
    obtain ⟨n,rfl⟩ := lt_omega0.mp a
    exact ⟨n,b.trans ((isNormal_opow one_lt_omega0).strictMono (Nat.cast_lt.mpr (Nat.lt_succ_self n)))⟩
  intro n
  apply Rise.via _ (markedRise (n+1))
  rintro U W c len pos rfl g
  rw [show U ++ [[(c,4)],[(c+1,4)]] = U ++ [[(c,4)]] ++ [[(c+1,4)]] by simp] at g ⊢
  have cut := R5KFairLevels.copyHistory (c:=c+1) (by simp [len]) (by omega) (a:=3) g n
  have e : (U ++ [[(c,4)]]).getD (c+1) [] = [(c,4)] := by
    rw [List.getD_append_right _ _ _ _ len.le]; simp [len]
  rw [e,show scan [(c,4)] [(c+1,3)] = [(c,4)] by simp [scan]] at cut
  have eq : R5KFairLevels.nextRow (c+1) 3 [(c,4)] = R5KFairLevels.row c := by
    funext i; simp [R5KFairLevels.nextRow,R5KFairLevels.row,push,QB.shift]
  rw [R5KFairLevels.copies,eq,List.append_assoc] at cut
  refine ⟨_,markedFit c (n+1),cut,?_⟩
  rw [← List.singleton_append,← List.append_assoc,List.range_succ_eq_map,List.map_cons]
  exact (R5KFairLevels.cheaper (by simp) (c+1) 3 [(c,4)] [] _).le
end R5KFairCheckpoint
