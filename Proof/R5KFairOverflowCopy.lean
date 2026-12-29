import R5KFairOverflowForest
set_option autoImplicit false
noncomputable section
namespace R5KFairOverflow
open R5KLowerRestart R5KLowerRestart.Inner Ordinal BTBMS
open R5KLowerPrice.Bridge (blocks_next block_len suffix)
open R5KFairLevels (O)

variable {k : ℕ} {F G : Forest k} {α : O} {U V : Word} {c t : ℕ} {P Q R : Row}

/-- Compare the actual printed key at an arbitrary head position. -/
theorem cheaper (len : 0 < U.length) (P : Row) (c : ℕ) (R B : Row) (T : Word) :
    Inner.print 0 (U ++ (P ++ (c,k)::R)::T) < Inner.print 0 (U ++ [P ++ (c,k+1)::B]) := by
  apply (R5KFairLevels.cmp _ _ _ len).mpr
  simp only [R5KFairLevels.lines,List.zipIdx_cons,List.zipIdx_nil,List.map_cons,List.map_nil,
    Tree.cmpCols]
  induction P with
  | nil => simp [Tree.cmpCol,keyLabelCmp,R5KFairLevels.letterCmp]
  | cons x P ih =>
    simpa [Tree.cmpCol,Tree.cmp_self,keyLabelCmp] using ih

theorem Root.prepend (r : Root k c R) (q : Low k Q) : Root k c (Q ++ R) := by
  obtain ⟨P,B,p,rfl⟩ := r
  exact ⟨_,B,lowAppend q p,(List.append_assoc ..).symm⟩

/-- Each copy has the old external parent, and its children point to its own new root. -/
theorem copyFits (len : U.length = t+1) (le : c ≤ t) (r : Root k c R)
    (v : G.fits (t+1) (t+1) V) (q : Low k Q) (n : ℕ) :
    (repeatF (tree G) n).fits c t (R::V ++ blocks (U ++ [R] ++ V) (t+1) Q n) := by
  induction n with
  | zero =>
    rw [show blocks (U ++ [R] ++ V) (t+1) Q 0 = [] from rfl,List.append_nil]
    exact ⟨_,_,rfl,r,v⟩
  | succ n ih =>
    let D := U ++ [R] ++ V
    have h : (U ++ [R]).length = t+1+1 := by simp [len]
    have get : D.getD (t+1) [] = R := by
      unfold D; rw [List.append_assoc,List.getD_append_right _ _ _ _ len.le]; simp [len]
    have s : Root k c (suffix D (t+1) Q) := by
      rw [suffix,if_neg (Nat.succ_ne_zero _),get]; exact r.scanLow q
    rw [blocks_next,← List.append_assoc]
    refine ⟨_,_,rfl,ih,_,_,rfl,?_,?_⟩
    · have m := s.move (t+1) ((n+1)*(D.length-(t+1)))
      rw [QB.shift,if_neg (show ¬t+1 ≤ c by omega)] at m
      exact m.prepend (lowPush q _ _)
    · rw [show (U ++ [R] ++ V).drop (t+1+1) = V by rw [← h,List.drop_left],
        List.length_append,List.length_cons,block_len (by simp [len])]
      have m := G.move (b:=t+1) (d:=(n+1)*(D.length-(t+1))) v le_rfl
      rw [QB.shift,if_pos le_rfl] at m
      have a : t + (V.length+1+n*(D.length-(t+1))) + 1 = t+1+(n+1)*(D.length-(t+1)) := by
        rw [Nat.succ_mul]; simp only [D,List.length_append,h]; omega
      rw [a]; exact m

theorem Below.tree (s : Below F G) : Below (tree F) (tree G) := by
  rintro U W c t len pos le ⟨R,V,rfl,r,v⟩ g
  rw [← List.singleton_append,← List.append_assoc] at g ⊢
  obtain ⟨Y,q,a,b⟩ := s (by simp [len]) (by omega) le_rfl v g
  exact ⟨R::Y,⟨_,_,rfl,r,q⟩,by simpa using a,by simpa using b⟩

/-- Reserve a leaf at the end of the child forest, cut its distinguished head,
then read the entire output as siblings of the pruned tree. -/
theorem Next.copy (s : Next F G) (n : ℕ) : Below (tree F) (repeatF (tree G) (n+1)) := by
  rintro U W c t len pos le ⟨R,V,rfl,r,v⟩ g
  rw [← List.singleton_append,← List.append_assoc] at g ⊢
  obtain ⟨Y,A,y,⟨P,B,p,rfl⟩,src,b⟩ := s (by simp [len]) (by omega) le_rfl v g
  let D := U ++ [R] ++ Y
  let Q := P ++ [(t+1,k)]
  have q : Low k Q := lowAppend p (by simp [Low])
  have cut : History 0 (D ++ blocks D (t+1) Q (n+1)) :=
    .cut (P:=P) (B:=B) (a:=k+1) src (by simp [D,len]) (Nat.lt_succ_self k) (fun x m => (p x m).le) (by omega)
  refine ⟨_,copyFits len le r y q (n+1),by simpa [D] using cut,?_⟩
  apply le_trans _ b
  rw [← List.append_assoc,← List.singleton_append,← List.append_assoc,
    blocks,List.range_succ_eq_map,List.flatMap_cons,Nat.zero_mul,
    show push (t+1) 0 Q = Q by simp [push,QB.shift]]
  unfold Q
  rw [List.append_assoc P,List.singleton_append,List.cons_append]
  exact (cheaper (k:=k) (by simp [len]) _ _ _ _ _).le

theorem Height.power (h : Height F α) : Height (tree F) (omega0 ^ α) := by
  induction h with
  | zero => rw [opow_zero]; exact treeOne _
  | via s _ ih => exact .via s.tree ih
  | @lim F γ l f cof _ ih =>
    refine .lim (isSuccLimit_opow one_lt_omega0 l) (fun n => omega0 ^ f n) ?_ ih
    intro x lt
    obtain ⟨z,a,b⟩ := ((isNormal_opow one_lt_omega0).lt_iff_exists_lt l).mp lt
    obtain ⟨n,q⟩ := cof z a
    exact ⟨n,b.trans ((isNormal_opow one_lt_omega0).strictMono q)⟩
  | @up F G β s _ ih =>
    rw [opow_succ]
    have pos : (0 : O) < omega0 ^ β := opow_pos _ omega0_pos
    refine .lim (isSuccLimit_mul_right pos isSuccLimit_omega0)
      (fun n => omega0 ^ β * ((n+1+1 : ℕ) : O)) ?_ (fun n => .via (s.copy n) (ih.many (n+1)))
    intro x lt
    obtain ⟨z,l,b⟩ := ((isNormal_mul_right pos).lt_iff_exists_lt isSuccLimit_omega0).mp lt
    obtain ⟨n,rfl⟩ := lt_omega0.mp l
    exact ⟨n,b.trans ((isNormal_mul_right pos).strictMono (Nat.cast_lt.mpr (by omega)))⟩
#print axioms Height.power
end R5KFairOverflow
