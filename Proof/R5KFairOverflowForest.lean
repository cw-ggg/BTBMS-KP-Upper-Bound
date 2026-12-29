import R5KFairCheckpointTest
set_option autoImplicit false
noncomputable section
namespace R5KFairOverflow
open R5KLowerRestart R5KLowerRestart.Inner Ordinal BTBMS
open R5KFairSpan (trace head erase)
open R5KFairLevels (O)
open R5KFairCheckpoint (Pattern Rise)

abbrev Low (k : ℕ) (P : Row) := ∀ x ∈ P, x.2 = k
def Root (k c : ℕ) (R : Row) := ∃ P B : Row, Low k P ∧ R = P ++ (c,k+1)::B

variable {k c t b d : ℕ} {P Q R : Row}

theorem lowAppend (p : Low k P) (q : Low k Q) : Low k (P ++ Q) := fun x m =>
  (List.mem_append.mp m).elim (p x) (q x)

theorem lowPush (p : Low k P) (b d : ℕ) : Low k (push b d P) := by
  intro x h
  obtain ⟨y,m,rfl⟩ := List.mem_map.mp h
  exact p y m

theorem Root.move (h : Root k c R) (b d : ℕ) : Root k (QB.shift b d c) (push b d R) := by
  obtain ⟨P,B,p,rfl⟩ := h
  exact ⟨_,push b d B,lowPush p b d,List.map_append⟩

theorem Root.high (h : Root k c R) : k ≤ head R := by
  obtain ⟨P,B,p,rfl⟩ := h
  cases P with
  | nil => exact Nat.le_succ k
  | cons x P => exact (p x List.mem_cons_self).ge

theorem Root.scanLow (h : Root k c R) (q : Low k Q) : Root k c (scan R Q) := by
  obtain ⟨P,B,p,rfl⟩ := h
  induction Q generalizing P with
  | nil => rw [scan] <;> first | exact ⟨_,B,p,rfl⟩ | simp
  | cons x Q ih =>
    have e := q x List.mem_cons_self
    have l : Low k Q := fun y m => q y (List.mem_cons_of_mem _ m)
    cases P with
    | nil =>
      simp only [List.nil_append,scan,e,show ¬k+1 < k by omega,show ¬k+1 = k by omega,if_false]
      exact ih l (P:=[]) (by simp [Low])
    | cons y P =>
      rw [List.cons_append,scan,if_neg (by rw [p y List.mem_cons_self,e]; omega),
        if_pos ((p y List.mem_cons_self).trans e.symm)]
      exact ih l P fun z m => p z (List.mem_cons_of_mem _ m)

/-- The external parent and the last column before the forest are separate indices. -/
structure Forest (k : ℕ) where
  fits : ℕ → ℕ → Word → Prop
  high : ∀ {c t W}, fits c t W → ∀ i ∈ trace W, k ≤ i
  move : ∀ {c t W b d}, fits c t W → b ≤ t → fits (QB.shift b d c) (t+d) (W.map (push b d))

def empty : Forest k where
  fits _ _ W := W = []
  high := by rintro _ _ _ rfl; simp [trace]
  move := by rintro _ _ _ _ _ rfl _; rfl

def tree (F : Forest k) : Forest k where
  fits c t W := ∃ R V, W = R::V ∧ Root k c R ∧ F.fits (t+1) (t+1) V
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

def append (F G : Forest k) : Forest k where
  fits c t W := ∃ V T, W = V ++ T ∧ F.fits c t V ∧ G.fits c (t+V.length) T
  high := by
    rintro _ _ _ ⟨V,T,rfl,p,q⟩ i h
    rw [R5KFairSpan.trace_append] at h
    exact (List.mem_append.mp h).elim (F.high p i) (G.high q i)
  move := by
    rintro c t _ b d ⟨V,T,rfl,p,q⟩ le
    refine ⟨_,_,List.map_append,F.move p le,?_⟩
    rw [List.length_map,show t+d+V.length=t+V.length+d by omega]
    exact G.move q (by omega)

noncomputable def repeatF (F : Forest k) : ℕ → Forest k
  | 0 => F
  | n+1 => append (repeatF F n) F

def pattern (F : Forest k) : Pattern k where
  fits t W := ∃ c, c ≤ t ∧ F.fits c t W
  high := by rintro _ _ ⟨_,_,f⟩; exact F.high f
  move := by
    rintro _ _ b d ⟨c,l,f⟩ a
    exact ⟨QB.shift b d c,by unfold QB.shift; split <;> omega,F.move f a⟩

variable {F G : Forest k} {α β : O}

def Next (P Q : Forest k) := ∀ {U W : Word} {c t : ℕ}, U.length = t+1 → 0 < t → c ≤ t →
    P.fits c t W → History 0 (U ++ W) → ∃ V R, Q.fits c t V ∧ Root k c R ∧
      History 0 (U ++ V ++ [R]) ∧ Inner.print 0 (U ++ V ++ [R]) ≤ Inner.print 0 (U ++ W)

def Below (P Q : Forest k) := ∀ {U W : Word} {c t : ℕ}, U.length = t+1 → 0 < t → c ≤ t →
    P.fits c t W → History 0 (U ++ W) → ∃ V, Q.fits c t V ∧
      History 0 (U ++ V) ∧ Inner.print 0 (U ++ V) ≤ Inner.print 0 (U ++ W)

inductive Height : Forest k → O → Prop where
  | zero {P : Forest k} : Height P 0
  | up {P Q : Forest k} {α : O} : Next P Q → Height Q α → Height P (Order.succ α)
  | lim {P : Forest k} {α : O} (l : Order.IsSuccLimit α) (f : ℕ → O) (cof : ∀ β < α, ∃ n, β < f n)
      (points : ∀ n, Height P (f n)) : Height P α
  | via {P Q : Forest k} {α : O} : Below P Q → Height Q α → Height P α

theorem Height.rise (h : Height F α) : Rise k (pattern F) α := by
  induction h with
  | zero => exact .zero
  | lim l f cof _ ih => exact .lim l f cof ih
  | up s _ ih =>
    apply Rise.up _ ih
    rintro U W t len pos ⟨c,le,f⟩ g
    obtain ⟨V,R,v,r,a,b⟩ := s len pos le f g
    exact ⟨V,R,⟨c,le,v⟩,r.high,a,b⟩
  | via s _ ih =>
    apply Rise.via _ ih
    rintro U W t len pos ⟨c,le,f⟩ g
    obtain ⟨V,v,a,b⟩ := s len pos le f g
    exact ⟨V,⟨c,le,v⟩,a,b⟩

variable {X Y : Forest k}
theorem Next.left (s : Next X Y) (T : Forest k) : Next (append T X) (append T Y) := by
  rintro U W c t len pos le ⟨V,X,rfl,t,p⟩ g
  rw [← List.append_assoc] at g ⊢
  obtain ⟨Y,R,q,a,h,l⟩ := s (by simp; omega) (by omega) (by omega) p g
  exact ⟨V ++ Y,R,⟨_,_,rfl,t,q⟩,a,by rwa [← List.append_assoc],by rwa [← List.append_assoc]⟩

theorem Below.left (s : Below X Y) (T : Forest k) : Below (append T X) (append T Y) := by
  rintro U W c t len pos le ⟨V,X,rfl,t,p⟩ g
  rw [← List.append_assoc] at g ⊢
  obtain ⟨Y,q,h,l⟩ := s (by simp; omega) (by omega) (by omega) p g
  exact ⟨V ++ Y,⟨_,_,rfl,t,q⟩,by rwa [← List.append_assoc],by rwa [← List.append_assoc]⟩

theorem tail (X Y : Forest k) : Below (append X Y) X := by
  rintro U W c t len pos le ⟨V,T,rfl,p,_⟩ g
  rw [← List.append_assoc] at g ⊢
  refine ⟨_,p,erase g (by simp; omega),?_⟩
  cases T with
  | nil => simp
  | cons r t =>
    exact le_of_lt (by simpa only [List.append_nil] using
      (R5KFairLevels.cmp (U ++ V) [] (r::t) (by simp; omega)).mpr rfl)

theorem Height.add (p : Height X α) (q : Height Y β) : Height (append X Y) (α + β) := by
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

theorem Height.many (p : Height F α) (n : ℕ) : Height (repeatF F n) (α * ((n+1 : ℕ) : O)) := by
  induction n with
  | zero => simpa [repeatF] using p
  | succ n ih => rw [R5KFairCompile.castNext (n+1),Ordinal.mul_succ]; exact ih.add p

theorem treeOne (F : Forest k) : Height (tree F) 1 := by
  rw [← show Order.succ (0 : O) = 1 from zero_add _]
  apply Height.up (Q:=empty) _ .zero
  rintro U W c t len pos le ⟨R,V,rfl,r,_⟩ g
  rw [← List.singleton_append,← List.append_assoc] at g ⊢
  refine ⟨[],R,rfl,r,?_⟩
  rw [List.append_nil]
  refine ⟨erase g (by simp; omega),?_⟩
  cases V with
  | nil => simp
  | cons a v => exact le_of_lt (by simpa only [List.append_nil] using
      (R5KFairLevels.cmp (U ++ [R]) [] (a::v) (by simp)).mpr rfl)
end R5KFairOverflow
