import R5KNextFixedStrip
set_option autoImplicit false
noncomputable section
namespace R5KNextFixed
open R5KLowerRestart.Inner R5KVarySeed Ordinal
open R5KFairLevels (O nextRow)
open R5KFairSpan (head trace)
open R5KFairOverflow (Forest Low)
open Strip (E)
variable {k d n : ℕ} {P : Family k} {α : O}

/-- 首指针紧邻且无低壳，允许任意余行。 -/
def peak (k d : ℕ) : Family k where
  atSize i := {
    fits := fun c t W => c = t ∧ k ≤ i+d+1 ∧ ∃ B : Row, W = [(c,i+d+1)::B]
    high := by
      rintro c t W ⟨_,l,B,rfl⟩ a m
      obtain rfl := List.mem_singleton.mp m
      exact l
    move := by
      rintro c t W b s ⟨rfl,l,B,rfl⟩ p
      exact ⟨by rw [QB.shift,if_pos p],by omega,push b s B,rfl⟩ }
  stable := by
    refine ⟨0,?_⟩
    rintro i j c t W _ l ⟨rfl,p,B,rfl⟩
    refine ⟨rfl,by omega,row i j B,?_⟩
    have e : liftAt i j (i+d+1) = j+d+1 := by unfold liftAt; split <;> omega
    simp only [widen,row,List.map_cons,e,List.map_nil]

/-- 两列紧邻的相对高头。第一列不动，第二列跨回第一列的父指针。 -/
theorem next (h : Flex (peak k d) α) : Flex (join (peak k d) (extra k)) (Order.succ α) := by
  apply Flex.up ⟨k+2,?_⟩ h
  rintro z l i U W c t len pt le _ ⟨V,T,rfl,⟨rfl,p,B,rfl⟩,A,rfl,a⟩ g
  let S : Row := (c,z+d+1)::B
  rw [← List.append_assoc] at g ⊢
  obtain ⟨R,e⟩ := Strip.raw g (by simp; omega)
  rw [show (U ++ [S]).length-1 = c+[S].length by simp [len]] at e
  rw [e] at g
  have hi : ∀ y ∈ trace [S], k+1 < y := by
    intro y m
    obtain rfl := List.mem_singleton.mp m
    change k+1 < z+d+1; omega
  obtain ⟨D,r,u,b⟩ := Strip.cross (W:=[]) (P:=[]) (B:=R) len pt hi (by simp [Low]) a
    (by simpa using g : History i (U ++ [S] ++ [] ++ [[] ++ (c+[S].length,head A)::R]))
  refine ⟨[S],D,⟨rfl,p,B,rfl⟩,r,by simpa using u,?_⟩
  rw [List.append_nil,List.nil_append,← e] at b
  exact b

def FitsPath (P : Family k) (a : ℕ → ℕ) (n : ℕ) := ∃ m, ∀ i ≥ m, ∀ c t R,
    (P.atSize i).fits (c+t) (c+t) ((List.range n).map fun x => nextRow c (a i) R (t+x))

theorem pairFits (k d : ℕ) : FitsPath (join (peak k d) (extra k)) (fun i => i+d+1) 2 := by
  refine ⟨k,?_⟩
  intro i l c t R
  refine ⟨[nextRow c (i+d+1) R t],[nextRow c (i+d+1) R (t+1)],rfl,
    ⟨rfl,by omega,_,rfl⟩,_,rfl,?_⟩
  change k < i+d+1; omega

variable {a : ℕ → ℕ}
theorem wrap (v : Index (k+1)) {Q : Family (k+2)} (h : FitsPath Q a n)
    (e : ∃ m, ∀ i ≥ m, k+1+(v.val i+1) = a i) : FitsPath (strip v Q) a (n+1) := by
  obtain ⟨m,b⟩ := h
  obtain ⟨s,g⟩ := e
  refine ⟨m+s,?_⟩
  intro i l c t R
  rw [List.range_succ_eq_map,List.map_cons,List.map_map]
  refine ⟨_,_,rfl,⟨[],push c (t+1) R,by simp [Low],?_⟩,?_⟩
  · rw [← g i (by omega)]; rfl
  change (Q.atSize i).fits (c+t+1) (c+t+1) _
  simpa [Function.comp_def,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using b i (by omega) c (t+1) R

/-- 对固定的取近支，先把域取够宽，再执行一次真实的末列切割。 -/
theorem movePath (h : FitsPath P a n) (nz : 0 < n)
    (sm : ∃ m, ∀ i ≥ m, a i < i+d+1) : Move (peak k d) P := by
  obtain ⟨m,b⟩ := h
  obtain ⟨s,g⟩ := sm
  refine ⟨m+s,?_⟩
  rintro z l i U W c t len pt le _ ⟨rfl,_,B,rfl⟩ original
  have lt := g z (by omega)
  have cut := History.cut (W:=U) (P:=[]) (B:=B) (c:=c) (a:=z+d+1) (b:=a z) (n:=n)
    original (by omega) lt (by simp) nz
  let R := scan (U.getD c []) [(c,a z)]
  have p := b z (by omega) c 0 R
  simp only [Nat.add_zero,Nat.zero_add] at p
  refine ⟨_,p,?_,?_⟩
  · have last : U.drop (c+1) = [] := List.drop_eq_nil_of_le len.le
    have nc : c ≠ 0 := by omega
    simpa [blocks,len,last,nc,R,nextRow,push,QB.shift,List.map_eq_flatMap] using cut
  cases n with
  | zero => omega
  | succ n =>
    rw [List.range_succ_eq_map,List.map_cons]
    exact (Strip.less (P:=[]) (by omega) lt c _ B _).le

#print axioms movePath
#print axioms next
end R5KNextFixed
