import R5KFairLevelsRank

/-! Between J n and J (n+1), cut the last h₂ to h₁. Each copy keeps the
unused h₂ below it, so the whole history remains legal at support zero. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairLevels
open BTBMS R5KLowerGap R5KLowerRestart R5KLowerRestart.Inner
open R5KLowerPrice.Bridge (ladder ladder_history ladder_key)

def row (n r : ℕ) : Row := [(n+1+r,3),(n,4)]
def word (n k : ℕ) := ladder n ++ (List.range k).map (row n)
def middle (n k : ℕ) := Inner.print 0 (word n k)

theorem ladder_next (n : ℕ) : ladder (n+1) = ladder n ++ [[(n+1,4)]] := by
  unfold ladder
  rw [List.range_succ,List.map_append]; rfl

theorem history (n k : ℕ) : History 0 (word n (k+1)) := by
  have h := ladder_history (n+1)
  rw [ladder_next] at h
  have len : (ladder n).length = n+2 := by simp [ladder]
  have last : (ladder n).getD (n+1) [] = [(n,4)] := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp [ladder]
  have cut := History.cut (i:=0) (W:=ladder n) (P:=[]) (c:=n+1) (a:=4) (B:=[]) (b:=3)
    (n:=k+1) h (by omega) (by decide) (by simp) (by omega)
  have drop : (ladder n).drop (n+1+1) = [] := List.drop_eq_nil_of_le (by omega)
  unfold blocks at cut
  rw [last] at cut
  simpa [word,len,drop,scan,push,QB.shift,row,List.map_eq_flatMap] using cut

theorem scope (W : Word) : Scoped 0 (Inner.print 0 W) := by
  let s : R5KLowerPrice.Bridge.Site 0 0 := ⟨id,strictMono_id,by simp⟩
  have e := s.wordKey W
  change _ = rename id _ at e
  rw [unit] at e
  rw [← e]
  exact R5KLowerRestart.closed _

abbrev Line := List (Label × Key)

theorem dropPrefix (A B C : List Line) : Tree.cmpCols keyLabelCmp (A ++ B) (A ++ C) =
    Tree.cmpCols keyLabelCmp B C := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    rw [List.cons_append,List.cons_append,Tree.cmpCols,Tree.cmpCol_self,Ordering.eq_then,ih]

def lines (W : Word) (i : ℕ) : List Line := (W.zipIdx i).map fun r =>
  r.1.map fun e => ((true,e.1+1),letter 0 r.2 e.2)

theorem cmp (W U V : Word) (len : 0 < W.length) :
    Inner.print 0 (W ++ U) < Inner.print 0 (W ++ V) ↔
    Tree.cmpCols keyLabelCmp (lines U (2+(W.drop 1).length))
      (lines V (2+(W.drop 1).length)) = .lt := by
  rw [Key.lt_iff_keyCmp]
  simp only [Inner.print,List.drop_append_of_le_length len,List.zipIdx_append,List.map_append,
    keyCmp,Tree.cmp,Tree.cmpCols,Tree.cmpCol_self,Ordering.eq_then,dropPrefix]
  rfl

theorem increasing (n : ℕ) : StrictMono (middle n) := by
  apply strictMono_nat_of_lt_succ
  intro k
  have eq : word n (k+1) = word n k ++ [row n k] := by
    unfold word; rw [List.range_succ,List.map_append,List.append_assoc]; rfl
  unfold middle
  rw [eq]
  have len : 0 < (word n k).length := by simp [word,ladder]
  simpa only [List.append_nil] using (cmp (word n k) [] [row n k] len).mpr rfl

theorem below (n k : ℕ) : middle n (k+1) < J (n+1) := by
  rw [← ladder_key,ladder_next,middle,word,List.range_succ_eq_map,List.map_cons]
  apply (cmp _ _ _ (by simp [ladder])).mpr
  have letters (i : ℕ) : Tree.cmp keyLabelCmp (letter 0 i 3) (letter 0 i 4) = .lt := by
    simp [letter,Tree.cmp,Tree.cmpCols,Tree.cmpCol,Tree.empty,keyLabelCmp,List.replicate_succ]
  simp [lines,row,Tree.cmpCols,Tree.cmpCol,
    keyLabelCmp,letters]

theorem above (n k : ℕ) : J n < middle n (k+1) := by
  have eq : middle n 0 = J n := by simp [middle,word,ladder_key]
  exact eq.symm.trans_lt (increasing n (Nat.succ_pos k))

theorem valid {n : ℕ} (h : 14 ≤ n) (k : ℕ) : Valid (middle n (k+1)) := by
  have le := (prices.monotone h).trans (above n k).le
  exact ⟨.history (history n k) (scope _) ((show relKey 0 (price 0 4) ≤ J 14 by
    decide +kernel).trans le),le⟩

#print axioms valid
end R5KFairLevels
