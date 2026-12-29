import R5KVarySeedPrice
/-! Extending the Deep forest argument of R5KFairOverflow. Every step must work
at every support size, including copies changing the distinguished head. -/
set_option autoImplicit false
noncomputable section
namespace R5KVarySeed
open R5KLowerRestart R5KLowerRestart.Inner Ordinal
open R5KFairLevels (O)
open R5KFairOverflow (Forest Root Low empty append repeatF lowAppend)
open R5KFairOverflow.Deep (node path pathFits copyFits Clear clear gap line theta level pos limit cof nextLevel)
variable {k j : ℕ} {F G X Y : Forest k} {α β : O}

def Reserve (P Q : Forest k) := ∀ {i : ℕ} {U W : Word} {c t : ℕ}, U.length = t+1 → 0 < t → c ≤ t → Clear k c U →
    P.fits c t W → History i (U ++ W) → ∃ V R, Q.fits c t V ∧ Root k c R ∧
      History i (U ++ V ++ [R]) ∧ Inner.print i (U ++ V ++ [R]) ≤ Inner.print i (U ++ W)

def Step (P Q : Forest k) := ∀ {i : ℕ} {U W : Word} {c t : ℕ}, U.length = t+1 → 0 < t → c ≤ t → Clear k c U →
    P.fits c t W → History i (U ++ W) → ∃ V, Q.fits c t V ∧
      History i (U ++ V) ∧ Inner.print i (U ++ V) ≤ Inner.print i (U ++ W)

inductive Growth : Forest k → O → Prop where
  | zero {P : Forest k} : Growth P 0
  | up {P Q : Forest k} {α : O} : Reserve P Q → Growth Q α → Growth P (Order.succ α)
  | lim {P : Forest k} {α : O} (l : Order.IsSuccLimit α) (f : ℕ → O) (cof : ∀ β < α, ∃ n, β < f n)
      (points : ∀ n, Growth P (f n)) : Growth P α
  | via {P Q : Forest k} {α : O} : Step P Q → Growth Q α → Growth P α

theorem Reserve.left (s : Reserve X Y) (T : Forest k) : Reserve (append T X) (append T Y) := by
  rintro i U W c t len pos le hi ⟨V,X,rfl,u,p⟩ g
  rw [← List.append_assoc] at g ⊢
  obtain ⟨Y,R,q,a,h,l⟩ := s (by simp; omega) (by omega) (by omega) (by
    rw [Clear,List.drop_append_of_le_length (by omega : c+1 ≤ U.length),R5KFairSpan.trace_append]
    exact fun i m => (List.mem_append.mp m).elim (hi i) (T.high u i)) p g
  exact ⟨V ++ Y,R,⟨_,_,rfl,u,q⟩,a,by rwa [← List.append_assoc],by rwa [← List.append_assoc]⟩

theorem Step.left (s : Step X Y) (T : Forest k) : Step (append T X) (append T Y) := by
  rintro i U W c t len pos le hi ⟨V,X,rfl,u,p⟩ g
  rw [← List.append_assoc] at g ⊢
  obtain ⟨Y,q,h,l⟩ := s (by simp; omega) (by omega) (by omega) (by
    rw [Clear,List.drop_append_of_le_length (by omega : c+1 ≤ U.length),R5KFairSpan.trace_append]
    exact fun i m => (List.mem_append.mp m).elim (hi i) (T.high u i)) p g
  exact ⟨V ++ Y,⟨_,_,rfl,u,q⟩,by rwa [← List.append_assoc],by rwa [← List.append_assoc]⟩

theorem tail (X Y : Forest k) : Step (append X Y) X := by
  rintro i U W c t len pos le hi ⟨V,T,rfl,p,_⟩ g
  rw [← List.append_assoc] at g ⊢
  refine ⟨_,p,erase g (by simp; omega),?_⟩
  exact prefix_le i (by simp; omega) T

theorem Growth.add (p : Growth X α) (q : Growth Y β) : Growth (append X Y) (α + β) := by
  induction q with
  | zero => rw [add_zero]; exact .via (tail _ _) p
  | up s _ ih =>
    rw [show ∀ b : O, α + Order.succ b = Order.succ (α + b) from fun b => (add_assoc α b 1).symm]
    exact .up (s.left X) ih
  | via s _ ih => exact .via (s.left X) ih
  | @lim v γ l f cof _ ih =>
    refine .lim (isSuccLimit_add _ l) (fun n => α + f n) ?_ ih
    intro b lt
    obtain ⟨c,a,e⟩ := ((isNormal_add_right α).lt_iff_exists_lt l).mp lt
    obtain ⟨n,b'⟩ := cof c a
    exact ⟨n,e.trans ((isNormal_add_right α).strictMono b')⟩

theorem Growth.many (p : Growth F α) (n : ℕ) : Growth (repeatF F n) (α * ((n+1 : ℕ) : O)) := by
  induction n with
  | zero => simpa [repeatF] using p
  | succ n ih => rw [R5KFairCompile.castNext (n+1),Ordinal.mul_succ]; exact ih.add p

theorem unitNode (F : Forest k) : Growth (node 0 F) 1 := by
  rw [← show Order.succ (0 : O) = 1 from zero_add _]
  apply Growth.up (Q:=empty) _ .zero
  rintro i U W c t len pos le _ ⟨R,V,rfl,r,_⟩ g
  rw [← List.singleton_append,← List.append_assoc] at g ⊢
  refine ⟨[],R,rfl,r,?_⟩
  rw [List.append_nil]
  exact ⟨erase g (by simp; omega),prefix_le i (by simp) V⟩

theorem Step.node (j : ℕ) (s : Step F G) : Step (node j F) (node j G) := by
  rintro i U W c t len pos le _ ⟨R,V,rfl,r,v⟩ g
  rw [← List.singleton_append,← List.append_assoc] at g ⊢
  obtain ⟨Y,q,a,b⟩ := s (by simp [len]) (by omega) le_rfl (clear (by simp [len])) v g
  exact ⟨R::Y,⟨_,_,rfl,r,q⟩,by simpa using a,by simpa using b⟩

/-- Reserve a leaf at the end of the child forest, cut its distinguished head,
then read the entire output as siblings of the pruned tree. -/
theorem Reserve.copy (j : ℕ) (s : Reserve F G) (n : ℕ) : Step (node j F) (repeatF (node j G) (n+1)) := by
  rintro i U W c t len pos le _ ⟨R,V,rfl,r,v⟩ g
  rw [← List.singleton_append,← List.append_assoc] at g ⊢
  obtain ⟨Y,A,y,⟨P,B,p,rfl⟩,src,b⟩ := s (by simp [len]) (by omega) le_rfl (clear (by simp [len])) v g
  let D := U ++ [R] ++ Y
  let Q := P ++ [(t+1,k)]
  have q : Low k Q := lowAppend p (by simp [Low])
  have cut : History i (D ++ blocks D (t+1) Q (n+1)) :=
    .cut (P:=P) (B:=B) (a:=k+1) src (by simp [D,len]) (Nat.lt_succ_self k) (fun x m => (p x m).le) (by omega)
  refine ⟨_,copyFits len le r y q (n+1),by simpa [D] using cut,?_⟩
  apply le_trans _ b
  rw [← List.append_assoc,← List.singleton_append,← List.append_assoc,
    blocks,List.range_succ_eq_map,List.flatMap_cons,Nat.zero_mul,
    show push (t+1) 0 Q = Q by simp [push,QB.shift]]
  unfold Q
  rw [List.append_assoc P,List.singleton_append,List.cons_append]
  exact (cheaper i (k:=k) (by simp [len]) _ _ _ _ _).le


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
theorem toPath (n : ℕ) : Step (node (j+1) F) (path k j (n+1)) := by
  rintro i U W c t len pos le hi ⟨R,V,rfl,⟨P,B,p,rfl⟩,_⟩ g
  rw [← List.singleton_append,← List.append_assoc] at g ⊢
  have src := erase g (by simp; omega)
  let Q := P ++ [(c,k+1+j)]
  have cut : History i (U ++ blocks U c Q (n+1)) :=
    .cut (P:=P) (a:=k+1+(j+1)) (B:=B) src (by omega) (by omega)
      (fun x m => by rw [p x m]; omega) (by omega)
  refine ⟨_,pathFits len le hi p (n+1),cut,?_⟩
  have tail : Inner.print i (U ++ [P ++ (c,k+1+(j+1))::B]) ≤
      Inner.print i (U ++ [P ++ (c,k+1+(j+1))::B] ++ V) := by
    exact prefix_le i (by simp) V
  apply le_trans _ tail
  rw [blocks,List.range_succ_eq_map,List.flatMap_cons,Nat.zero_mul]
  rw [show push c 0 (P ++ [(c,k+1+j)]) = P ++ [(c,k+1+j)] by simp [push,QB.shift],
    List.append_assoc P,List.singleton_append,List.cons_append]
  exact (cheaper i (k:=k+1+j) (by omega) _ _ _ _ _).le

theorem pathGrowth {k : ℕ} (base : ∀ F : Forest k, Growth (node j F) (theta j))
    (n : ℕ) : Growth (path k j n) (level j n) := by
  induction n with
  | zero => exact .zero
  | succ n ih =>
    rw [nextLevel,path]
    apply power (pos j) base
    simpa only [zero_add] using (Growth.zero (P:=gap k)).add ih

theorem base (k j : ℕ) : ∀ F : Forest k, Growth (node j F) (theta j) := by
  induction j with
  | zero => exact fun F => unitNode F
  | succ j ih =>
    intro F
    exact .lim (limit j) (fun n => level j (n+1)) (fun _ l => cof l)
      (fun n => .via (toPath n) (pathGrowth ih (n+1)))

theorem grow {k : ℕ} {F : Forest k} (j : ℕ) (h : Growth F α) :
    Growth (node j F) (theta j * omega0 ^ α) := power (pos j) (base k j) h

theorem lineGrowth (k j n : ℕ) : Growth (line k j n) (level j n) := by
  induction n with
  | zero => exact .zero
  | succ n ih => rw [nextLevel]; exact grow j ih

theorem fitLine {i : ℕ} (h : k+1+j = i+4) (b n : ℕ) :
    ∃ W, ladder i (b+n) = ladder i b ++ W ∧ (line k j n).fits (b+1) (b+1) W := by
  induction n generalizing b with
  | zero => exact ⟨[],by simp,rfl⟩
  | succ n ih =>
    obtain ⟨W,e,m⟩ := ih (b+1)
    refine ⟨[(b+1,i+4)]::W,?_,_,_,rfl,⟨[],[],by simp [Low],by rw [h]; rfl⟩,m⟩
    rw [show b+(n+1)=b+1+n by omega,e,ladder_next,List.append_assoc]; rfl

#print axioms grow
#print axioms fitLine
end R5KVarySeed
