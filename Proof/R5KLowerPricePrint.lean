import R5KLowerPriceShape

/-! Interpret an entire source alphabet at once, including erased letters. -/
set_option autoImplicit false
namespace R5KLowerPrice.Bridge
open BTBMS R5KLowerRestart
open R5KLowerRestart.Inner (Row Word)
variable {i u v w a b c j : Nat} {D X : Word} {Q R : Row}

structure Site (i u : Nat) where
  f : Nat → Nat
  strict : StrictMono f
  low : ∀ x, x < i → f x < u

namespace Site
variable (s : Site i u)

def num (v a : Nat) : Nat := if a = 0 then 0 else if a ≤ i then s.f (a-1)+1 else v+(a-i)

def symbol (v a : Nat) := glyph v (s.num v a)

theorem inc (l : u ≤ v) : StrictMono (s.num v) := by
  apply strictMono_nat_of_lt_succ
  intro a
  by_cases e : a = 0
  · subst a; simp [num]; split <;> omega
  have small : a ≤ i → s.f (a-1) < u := fun _ => s.low _ (by omega)
  have lt := s.strict (show a-1 < a by omega)
  simp only [num,if_neg e,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
  split_ifs <;> omega

theorem num_map (l : u ≤ v) :
    (s.symbol v a) = .node [if a=0 then [(v,.empty)] else
      if a ≤ i then [(v,.empty),(s.f (a-1),.empty)] else repeats v (a-i+1)] := by
  unfold symbol glyph num
  split
  · rfl
  split
  next h hi =>
    rw [digits,if_pos ((s.low _ (by omega)).trans_le l)]
  next h hi =>
    rw [show v+(a-i)=v+(a-i-1)+1 by omega,digits,if_neg (by omega),
      show v+(a-i-1)-v+2 = a-i+1 by omega]

theorem norm (l : u ≤ v) (a : Nat) :
    relKey v (s.symbol v a) = relKey u (s.symbol u a) := by
  rw [s.num_map l,s.num_map le_rfl]
  by_cases z : a=0
  · subst a; simp [relKey_eq_map,Tree.map,Tree.mapCols,Tree.mapCol,Tree.empty,relLabel]
  by_cases h : a ≤ i
  · have t := s.low (a-1) (by omega)
    simp [relKey_eq_map,Tree.map,Tree.mapCols,Tree.mapCol,Tree.empty,relLabel,h,z,t,t.trans_le l]
  simp [relKey_eq_map,Tree.map,Tree.mapCols,Scan.treeMapCol_eq_map,Tree.empty,relLabel,h,z,repeats]

theorem compare_sym (l : u ≤ v) (m : u ≤ w) (a b : Nat) :
    keyCmp (relKey v (s.symbol v a)) (relKey w (s.symbol w b)) = compare a b := by
  rw [s.norm l,s.norm m,← Key.compare_eq_keyCmp]
  have sm : StrictMono (fun a => relKey u (s.symbol u a)) :=
    fun _ _ h => (relKey_lt_iff ..).mpr (mono _ (s.inc le_rfl h))
  rw [Key.compare_eq_keyCmp]
  rcases lt_trichotomy a b with h|rfl|h
  · rw [Nat.compare_eq_lt.mpr h]; exact sm h
  · rw [Nat.compare_eq_eq.mpr rfl]; exact Tree.cmp_self keyLabelCmp _
  rw [Nat.compare_eq_gt.mpr h]
  have t := (Key.lt_iff_keyCmp _ _).mp (sm h)
  exact (Tree.cmp_eq_swap keyLabelCmp _ _).trans (congrArg Ordering.swap t)

def line (j : Nat) (R : Row) : Column := R.map fun x => (u+1+x.1,s.symbol (u+1+j) x.2)

def lines (j : Nat) (D : Word) : W := (D.zipIdx j).map fun x => s.line x.2 x.1

def dummy (u : Nat) : Column := [(u,glyph (u+1) 0)]

def word (D : Word) : W := dummy u :: s.lines 1 (D.drop 1)

theorem word_length (h : 0 < D.length) : (s.word D).length = D.length := by
  simp [word,lines]; omega

theorem lines_add : s.lines j (D ++ X) = s.lines j D ++ s.lines (j+D.length) X := by
  simp [lines,List.zipIdx_append]

theorem word_add (h : 0 < D.length) : s.word (D ++ X) = s.word D ++ s.lines D.length X := by
  simp [word,List.drop_append_of_le_length h,s.lines_add,show 1+(D.length-1) = D.length by omega]

theorem word_get (h : 0 < j) (e : D[j]? = some R) : (s.word D)[j]? = some (s.line j R) := by
  obtain _|j := j
  · omega
  simp [word,lines,List.getElem?_zipIdx,show 1+j=j+1 by omega,e]

theorem body : (s.word D).drop (c+1) = s.lines (c+1) (D.drop (c+1)) := by
  apply List.ext_getElem?
  intro k
  simp [word,lines,List.getElem?_zipIdx,show 1+(c+k)=c+1+k by omega]
  rw [show c+k+1=c+1+k by omega]

theorem symKey (k a : Nat) : relKey u (s.symbol (u+k) a) = rename s.f (Inner.letter i k a) := by
  rw [s.num_map (by omega)]
  by_cases z : a = 0
  · simp [z,Inner.letter,rename,renameLabel,Tree.map,Tree.mapCols,Tree.mapCol,Tree.empty,
      relKey_eq_map,relLabel]
  by_cases h : a ≤ i
  · have lt := s.low (a-1) (by omega)
    simp [z,h,Inner.letter,rename,renameLabel,Tree.map,Tree.mapCols,Tree.mapCol,Tree.empty,
      relKey_eq_map,relLabel,lt]
  simp [z,h,Inner.letter,rename,renameLabel,Tree.map,Tree.mapCols,Scan.treeMapCol_eq_map,
    Tree.empty,relKey_eq_map,relLabel,repeats]

theorem lineKey (j : Nat) (R : Row) : Tree.mapCol (relLabel u) (s.line j R) =
    Tree.mapCol (renameLabel s.f) (R.map fun e => ((true,e.1+1),Inner.letter i (j+1) e.2)) := by
  simp only [line,Scan.treeMapCol_eq_map,List.map_map]
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply]
  apply Prod.ext
  · simp [relLabel,renameLabel,show ¬u+1+x.1<u by omega,show u+1+x.1-u=x.1+1 by omega]
  change relKey u (s.symbol _ _) = _
  rw [show u+1+j=u+(j+1) by omega,s.symKey]; rfl

theorem wordKey (D : Word) : key u (s.word D) = rename s.f (Inner.print i D) := by
  have cols (Z : Word) (j : Nat) : Tree.mapCols (relLabel u) (s.lines j Z) =
      Tree.mapCols (renameLabel s.f) ((Z.zipIdx (j+1)).map fun r =>
        r.1.map fun e => ((true,e.1+1),Inner.letter i r.2 e.2)) := by
    induction Z generalizing j with
    | nil => rfl
    | cons a Z ih =>
      simp only [lines,List.zipIdx_cons,List.map_cons,Tree.mapCols,s.lineKey]
      rw [← ih]; rfl
  simp only [key,word,relKey_eq_map,Inner.print,rename,Tree.map,Tree.mapCols,cols]
  simp [dummy,Tree.mapCol,Tree.map,Tree.mapCols,Tree.empty,relLabel,glyph,digits,repeats,renameLabel,Inner.letter]

end Site
end R5KLowerPrice.Bridge
