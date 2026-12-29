import R5KFairOverflowGrowth
set_option autoImplicit false
noncomputable section
namespace R5KFairOverflow
open R5KLowerRestart R5KLowerRestart.Inner Ordinal BTBMS
open R5KLowerPrice.Bridge (blocks_next block_len suffix)
open R5KFairLevels (O)

open R5KFairSpan (trace head erase)
namespace Deep
def Branch (k j c : ℕ) (R : Row) := ∃ P B : Row, Low k P ∧ R = P ++ (c,k+1+j)::B

variable {k j c t b d : ℕ} {P Q R : Row}

theorem Branch.move (h : Branch k j c R) (b d : ℕ) : Branch k j (QB.shift b d c) (push b d R) := by
  obtain ⟨P,B,p,rfl⟩ := h
  exact ⟨_,push b d B,lowPush p b d,List.map_append⟩

theorem Branch.high (h : Branch k j c R) : k ≤ head R := by
  obtain ⟨P,B,p,rfl⟩ := h
  cases P with
  | nil => exact show k ≤ k+1+j by omega
  | cons x P => exact (p x List.mem_cons_self).ge

theorem Branch.scanLow (h : Branch k j c R) (q : Low k Q) : Branch k j c (scan R Q) := by
  obtain ⟨P,B,p,rfl⟩ := h
  induction Q generalizing P with
  | nil => rw [scan] <;> first | exact ⟨_,B,p,rfl⟩ | simp
  | cons x Q ih =>
    have e := q x List.mem_cons_self
    have l : Low k Q := fun y m => q y (List.mem_cons_of_mem _ m)
    cases P with
    | nil =>
      simp only [List.nil_append,scan,e,show ¬k+1+j < k by omega,show ¬k+1+j = k by omega,if_false]
      exact ih l (P:=[]) (by simp [Low])
    | cons y P =>
      rw [List.cons_append,scan,if_neg (by rw [p y List.mem_cons_self,e]; omega),
        if_pos ((p y List.mem_cons_self).trans e.symm)]
      exact ih l P fun z m => p z (List.mem_cons_of_mem _ m)

def node (j : ℕ) (F : Forest k) : Forest k where
  fits c t W := ∃ R V, W = R::V ∧ Branch k j c R ∧ F.fits (t+1) (t+1) V
  high := by
    rintro _ _ _ ⟨R,V,rfl,r,v⟩ i h
    rcases List.mem_cons.mp h with e|m
    · rw [e]; exact r.high
    exact F.high v i m
  move := by
    rintro c t _ b d ⟨R,V,rfl,r,v⟩ le
    refine ⟨_,_,rfl,r.move _ _,?_⟩
    have a := F.move (d:=d) v (show b ≤ t+1 by omega)
    rwa [QB.shift,if_pos (show b ≤ t+1 by omega),show t+1+d=t+d+1 by omega] at a

variable {k : ℕ} {F G : Forest k} {α : O} {U V : Word} {c t : ℕ} {P Q R : Row}

theorem Branch.prepend (r : Branch k j c R) (q : Low k Q) : Branch k j c (Q ++ R) := by
  obtain ⟨P,B,p,rfl⟩ := r
  exact ⟨_,B,lowAppend q p,(List.append_assoc ..).symm⟩

/-- Each copy has the old external parent, and its children point to its own new root. -/
theorem copyFits (len : U.length = t+1) (le : c ≤ t) (r : Branch k j c R)
    (v : G.fits (t+1) (t+1) V) (q : Low k Q) (n : ℕ) :
    (repeatF (node j G) n).fits c t (R::V ++ blocks (U ++ [R] ++ V) (t+1) Q n) := by
  induction n with
  | zero =>
    rw [show blocks (U ++ [R] ++ V) (t+1) Q 0 = [] from rfl,List.append_nil]
    exact ⟨_,_,rfl,r,v⟩
  | succ n ih =>
    let D := U ++ [R] ++ V
    have h : (U ++ [R]).length = t+1+1 := by simp [len]
    have get : D.getD (t+1) [] = R := by
      unfold D; rw [List.append_assoc,List.getD_append_right _ _ _ _ len.le]; simp [len]
    have s : Branch k j c (suffix D (t+1) Q) := by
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

theorem Step.node (j : ℕ) (s : Step F G) : Step (node j F) (node j G) := by
  rintro U W c t len pos le _ ⟨R,V,rfl,r,v⟩ g
  rw [← List.singleton_append,← List.append_assoc] at g ⊢
  obtain ⟨Y,q,a,b⟩ := s (by simp [len]) (by omega) le_rfl (clear (by simp [len])) v g
  exact ⟨R::Y,⟨_,_,rfl,r,q⟩,by simpa using a,by simpa using b⟩

/-- Reserve a leaf at the end of the child forest, cut its distinguished head,
then read the entire output as siblings of the pruned tree. -/
theorem Reserve.copy (j : ℕ) (s : Reserve F G) (n : ℕ) : Step (node j F) (repeatF (node j G) (n+1)) := by
  rintro U W c t len pos le _ ⟨R,V,rfl,r,v⟩ g
  rw [← List.singleton_append,← List.append_assoc] at g ⊢
  obtain ⟨Y,A,y,⟨P,B,p,rfl⟩,src,b⟩ := s (by simp [len]) (by omega) le_rfl (clear (by simp [len])) v g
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


/-- A level is supplied by a uniform base estimate for a root with arbitrary children. -/
theorem power {γ : O} (p : 0 < γ) (base : ∀ F : Forest k, Growth (node j F) γ)
    (h : Growth F α) : Growth (node j F) (γ * omega0 ^ α) := by
  induction h with
  | zero => rw [opow_zero,mul_one]; exact base _
  | via s _ ih => exact .via (s.node j) ih
  | @lim F β l f cof _ ih =>
    refine .lim (isSuccLimit_mul_right p (isSuccLimit_opow one_lt_omega0 l))
      (fun n => γ * omega0 ^ f n) ?_ ih
    intro x lt
    have norm := (isNormal_mul_right p).comp (isNormal_opow one_lt_omega0)
    obtain ⟨z,a,b⟩ := (norm.lt_iff_exists_lt l).mp lt
    obtain ⟨n,q⟩ := cof z a
    exact ⟨n,b.trans (norm.strictMono q)⟩
  | @up F G β s _ ih =>
    rw [opow_succ,← mul_assoc]
    have pos := mul_pos p (opow_pos β omega0_pos)
    refine .lim (isSuccLimit_mul_right pos isSuccLimit_omega0)
      (fun n => γ * omega0 ^ β * ((n+1+1 : ℕ) : O)) ?_ (fun n => .via (s.copy j n) (ih.many (n+1)))
    intro x lt
    obtain ⟨z,l,b⟩ := ((isNormal_mul_right pos).lt_iff_exists_lt isSuccLimit_omega0).mp lt
    obtain ⟨n,rfl⟩ := lt_omega0.mp l
    exact ⟨n,b.trans ((isNormal_mul_right pos).strictMono (Nat.cast_lt.mpr (by omega)))⟩
#print axioms power
end Deep
end R5KFairOverflow
