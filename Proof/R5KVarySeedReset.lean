import R5KVarySeedZeta
set_option autoImplicit false
noncomputable section
namespace R5KVarySeed.Strip
open R5KLowerRestart R5KLowerRestart.Inner R5KLowerGap Ordinal
open R5KFairOverflow (Forest empty Low)
open R5KFairLevels (O nextRow)
variable {r i j b n c : ℕ} {x y : O}

/-- A path may retain the whole donor suffix behind every chosen first head. -/
theorem nestPath (eq : r+2*(n+1)+j = i+3) (c t : ℕ) (R : Row) :
    ∃ F : Forest r, Growth F (height n j) ∧ F.fits (c+t) (c+t)
      ((List.range (n+1)).map fun k => nextRow c (i+3) R (t+k)) := by
  induction n generalizing r t with
  | zero =>
    refine ⟨strip j empty,?_,_,_,rfl,⟨[],push c (t+1) R,by simp [Low],?_⟩,rfl⟩
    · have g := stripGrowth j (Growth.zero (P:=(empty : Forest (r+2))))
      rw [advance,add_zero] at g; exact g
    rw [show r+1+(j+1)=i+3 by omega]; rfl
  | succ n ih =>
    obtain ⟨F,g,m⟩ := ih (r:=r+2) (by omega) (t+1)
    let a := 2*(n+1)+j
    have q : r+1+(a+1) = i+3 := by unfold a; omega
    refine ⟨strip a F,by rw [← absorb a]; exact stripGrowth a g,?_⟩
    rw [List.range_succ_eq_map,List.map_cons,List.map_map]
    refine ⟨_,_,rfl,⟨[],_,by simp [Low],by rw [q]; rfl⟩,?_⟩
    change F.fits (c+t+1) (c+t+1) _
    simpa [Function.comp_def,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using m

/-- A single real cut at the last head provides every finite number of layers. -/
theorem resetPath (b n j : ℕ) :
    let i := 2*(n+1)+j
    ∃ (F : Forest 3) (W : Word), Growth F (height n j) ∧ F.fits (b+1) (b+1) W ∧
      History i (ladder i b ++ W) ∧ Inner.print i (ladder i b ++ W) < J (b+1) := by
  let i := 2*(n+1)+j
  let U := ladder i b
  let c := b+1
  have original := ladder_history i (b+1)
  rw [ladder_next] at original
  have len : U.length = c+1 := by simp [U,ladder,c]
  have g := History.cut (W:=U) (P:=[]) (B:=[]) (c:=c) (a:=i+4) (b:=i+3) (n:=n+1)
    original (by omega) (by omega) (by simp) (by omega)
  let R := scan (U.getD c []) [(c,i+3)]
  obtain ⟨F,p,m⟩ := nestPath (r:=3) (i:=i) (n:=n) (j:=j) (by unfold i; omega) c 0 R
  simp only [Nat.add_zero,Nat.zero_add] at m
  refine ⟨F,_,p,m,?_,?_⟩
  · have last : U.drop (c+1) = [] := List.drop_eq_nil_of_le len.le
    have nz : c ≠ 0 := Nat.succ_ne_zero _
    simpa [blocks,len,last,nz,R,nextRow,push,QB.shift,List.map_eq_flatMap] using g
  rw [← ladder_key i,ladder_next,List.range_succ_eq_map,List.map_cons]
  exact cheaper (U:=U) (k:=i+3) i (by omega) [] c _ [] _

#print axioms resetPath
end R5KVarySeed.Strip
