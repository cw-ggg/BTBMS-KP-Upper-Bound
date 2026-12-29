import R5KFairLevelsPrice

/-! Iterate actual inner cuts. Only the first head of the last column is
cut, always to the immediate left. All residual heads stay in the word. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairLevels
open BTBMS R5KLowerGap R5KLowerRestart R5KLowerRestart.Inner Ordinal
open R5KFairCompile (castNext)

private theorem repeatCmp (x : Label × Key) (a : ℕ) :
    Tree.cmpCol keyLabelCmp (List.replicate a x) (List.replicate (a+1) x) = .lt := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [List.replicate_succ,List.replicate_succ (n := a+1),Tree.cmpCol,ih]
    simp [Tree.cmp_self,keyLabelCmp]

theorem letterCmp (i a : ℕ) : Tree.cmp keyLabelCmp (letter 0 i a) (letter 0 i (a+1)) = .lt := by
  have eq (b : ℕ) : letter 0 i b = Tree.node [List.replicate (b+1) ((true,i),Tree.empty)] := by
    cases b with
    | zero => rfl
    | succ b => simp [letter]
  rw [eq,eq,Tree.cmp,Tree.cmpCols,repeatCmp]; rfl

theorem extend {W : Word} (len : 0 < W.length) (R : Row) :
    Inner.print 0 W < Inner.print 0 (W ++ [R]) := by
  simpa only [List.append_nil] using (cmp W [] [R] len).mpr rfl

theorem cheaper {W : Word} (len : 0 < W.length) (c a : ℕ) (R S : Row) (V : Word) :
    Inner.print 0 (W ++ ((c,a)::R)::V) < Inner.print 0 (W ++ [(c,a+1)::S]) := by
  apply (cmp _ _ _ len).mpr
  simp [lines,Tree.cmpCols,Tree.cmpCol,keyLabelCmp,letterCmp]

def nextRow (c a : ℕ) (U : Row) (r : ℕ) := (c+r,a)::push c (r+1) U

def copies (W : Word) (c a : ℕ) (U : Row) (k : ℕ) :=
  W ++ (List.range k).map (nextRow c a U)

variable {W : Word} {c a : ℕ} {B : Row} {α : O}

theorem copyHistory (len : W.length = c+1) (pos : 0 < c)
    (h : History 0 (W ++ [(c,a+1)::B])) (k : ℕ) :
    History 0 (copies W c a (scan (W.getD c []) [(c,a)]) (k+1)) := by
  have cut := History.cut (i:=0) (W:=W) (P:=[]) (c:=c) (a:=a+1) (B:=B) (b:=a)
    (n:=k+1) h (by omega) (by omega) (by simp) (by omega)
  have drop : W.drop (c+1) = [] := List.drop_eq_nil_of_le len.le
  simpa [copies,blocks,len,drop,pos.ne',nextRow,push,QB.shift,List.map_eq_flatMap] using cut

theorem fromHistory {V : Word} (h : History 0 V)
    (start : Force (Inner.print 0 W) α) (lt : Inner.print 0 W < Inner.print 0 V) :
    Valid (Inner.print 0 V) := by
  have l := start.floor.trans lt.le
  exact ⟨.history h (scope _) ((show relKey 0 (price 0 4) ≤ J 14 by decide +kernel).trans l),l⟩

def degree (a : ℕ) : O := omega0 ^ (a : O)

/-- A last column with first head a contributes ω^a to the exponent.
The suffix B need not be empty, nor is it stripped from the history. -/
theorem boost (start : Force (Inner.print 0 W) α) (pos : 0 < α)
    (len : W.length = c+1) (adj : 0 < c) (h : History 0 (W ++ [(c,a)::B])) :
    Force (Inner.print 0 (W ++ [(c,a)::B])) (α * omega0 ^ degree a) := by
  induction a generalizing W c B α with
  | zero =>
    have lt := extend (W := W) (by omega) ((c,0)::B)
    rw [degree,Nat.cast_zero,opow_zero,opow_one]
    exact start.raise pos (fromHistory h start lt) lt
  | succ a ih =>
    let U := scan (W.getD c []) [(c,a)]
    let V := copies W c a U
    have finite (k : ℕ) : Force (Inner.print 0 (V k)) (α * omega0 ^ (degree a * (k : O))) := by
      induction k with
      | zero => simpa [V,copies] using start
      | succ k prev =>
        have eq : V (k+1) = V k ++ [(c+k,a)::push c (k+1) U] := by
          unfold V copies
          rw [List.range_succ,List.map_append,List.append_assoc]; rfl
        have t : History 0 (V (k+1)) := copyHistory len adj h k
        rw [eq] at t ⊢
        rw [castNext,Ordinal.mul_succ,opow_add,← mul_assoc]
        exact ih prev (mul_pos pos (opow_pos _ omega0_pos)) (by simp [V,copies,len]; omega)
          (by omega) t
    have less (k : ℕ) : Inner.print 0 (V k) < Inner.print 0 (W ++ [(c,a+1)::B]) := by
      cases k with
      | zero => simpa [V,copies] using extend (W := W) (by omega) ((c,a+1)::B)
      | succ k =>
        unfold V copies
        rw [List.range_succ_eq_map,List.map_cons]
        exact cheaper (by omega) c a _ _ _
    have lt := extend (W := W) (by omega) ((c,a+1)::B)
    apply limit (fromHistory h start lt) _ _ less finite
    intro d x l
    have eq : degree (a+1) = degree a * omega0 := by
      rw [degree,castNext,opow_succ]; rfl
    rw [eq] at l
    have norm := (((isNormal_add_right d).comp (isNormal_mul_right pos)).comp
      (isNormal_opow one_lt_omega0)).comp (isNormal_mul_right (show 0 < degree a from
        opow_pos _ omega0_pos))
    obtain ⟨r,m,z⟩ := (norm.lt_iff_exists_lt isSuccLimit_omega0).mp l
    obtain ⟨n,rfl⟩ := lt_omega0.mp m
    exact ⟨n,z⟩

theorem rungStep {n : ℕ} (start : Force (J n) α) (pos : 0 < α) :
    Force (J (n+1)) (α * omega0 ^ degree 4) := by
  open R5KLowerPrice.Bridge in
    have t := ladder_history (n+1)
    rw [← ladder_key] at start ⊢
    rw [ladder_next] at t ⊢
    exact boost start pos (by simp [ladder]) (Nat.succ_pos _) t

#print axioms boost
#print axioms rungStep
end R5KFairLevels
