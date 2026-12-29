import R5KVarySeedFixed
set_option autoImplicit false
noncomputable section
namespace R5KNextFixed
open R5KLowerRestart R5KLowerRestart.Inner R5KVarySeed
variable {i j : ℕ} {W : Word}

/-- 只在绝对标签末尾添字母。旧标签固定，相对字母整体右移。 -/
def liftAt (i j a : ℕ) := if a ≤ i then a else j+(a-i)

theorem lift_strict (h : i ≤ j) : StrictMono (liftAt i j) := by
  intro a b l
  unfold liftAt
  split <;> split <;> omega

def row (i j : ℕ) (R : Row) := R.map fun e => (e.1,liftAt i j e.2)
abbrev widen (i j : ℕ) (W : Word) := W.map (row i j)

theorem scan_map (h : i ≤ j) (R Q : Row) :
    row i j (scan R Q) = scan (row i j R) (row i j Q) := by
  induction R,Q using scan.induct with
  | case1 => simp [scan,row]
  | case2 R _ => cases R <;> simp [scan,row]
  | case3 a R b Q l ih =>
    rw [scan,if_pos l,ih]
    simp only [row,List.map_cons]
    rw [scan,if_pos (lift_strict h l)]
  | case4 a R b Q l e ih =>
    rw [scan,if_neg l,if_pos e,ih]
    simp only [row,List.map_cons]
    rw [scan,if_neg (mt (lift_strict h).lt_iff_lt.mp l),if_pos (congrArg _ e)]
  | case5 a R b Q l e ih =>
    rw [scan,if_neg l,if_neg e,ih]
    simp only [row,List.map_cons]
    rw [scan,if_neg (mt (lift_strict h).lt_iff_lt.mp l),if_neg (fun q => e ((lift_strict h).injective q))]

theorem blocks_map (h : i ≤ j) (c : ℕ) (Q : Row) (n : ℕ) :
    widen i j (blocks W c Q n) = blocks (widen i j W) c (row i j Q) n := by
  have get : (widen i j W).getD c [] = row i j (W.getD c []) := by
    simp only [widen,List.getD,List.getElem?_map]
    cases W[c]? <;> rfl
  simp only [blocks,get,widen,List.length_map,List.map_flatMap,List.map_cons,
    List.map_drop,List.map_map,Function.comp_def]
  congr 1
  funext a
  split
  · simp [row,push,List.map_map,Function.comp_def]
  rw [← scan_map h]
  simp [row,push,List.map_map,Function.comp_def]

theorem history_map (h : i ≤ j) (g : History i W) : History j (widen i j W) := by
  induction g with
  | start => simpa [widen,row,liftAt] using (History.start (i:=j))
  | drop _ l ih =>
    rw [widen,List.map_append,List.map_singleton] at ih
    exact .drop ih (by simpa)
  | @cut W P c a B b n _ l lt lo p ih =>
    rw [widen,List.map_append] at ih ⊢
    change History j (widen i j W ++ widen i j (blocks W c (P ++ [(c,b)]) n))
    rw [blocks_map h]
    simp only [row,List.map_append,List.map_cons] at ih ⊢
    apply History.cut ih (by simpa) (lift_strict h lt) _ p
    intro x m
    obtain ⟨y,u,rfl⟩ := List.mem_map.mp m
    exact (lift_strict h).monotone (lo _ u)

theorem letter_map (h : i ≤ j) (v a : ℕ) : letter j v (liftAt i j a) = letter i v a := by
  unfold letter liftAt
  split_ifs <;> first | rfl | omega | rw [show j+(a-i)-j = a-i by omega]

theorem printed (h : i ≤ j) (W : Word) : Inner.print j (widen i j W) = Inner.print i W := by
  have zero : letter j 1 0 = letter i 1 0 := rfl
  simp only [Inner.print,zero,widen,← List.map_drop,List.zipIdx_map,List.map_map,
    Function.comp_def,Prod.map,id_eq,row,letter_map h]

#print axioms history_map
#print axioms printed
end R5KNextFixed
