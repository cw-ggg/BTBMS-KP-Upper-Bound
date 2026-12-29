import R5KNextFixedWiden
set_option autoImplicit false
noncomputable section
namespace R5KNextFixed
open R5KLowerRestart.Inner R5KVarySeed R5KFairOverflow Ordinal
open R5KFairOverflow.Deep (Branch node gap)
open R5KFairLevels (O)
open R5KFairSpan (head trace)

/-- 每个字母域给一个原森林。超过有限门槛后，换域保持适合关系。 -/
structure Family (k : ℕ) where
  atSize : ℕ → Forest k
  stable : ∃ m, ∀ ⦃i j c t W⦄, m ≤ i → i ≤ j → (atSize i).fits c t W →
    (atSize j).fits c t (widen i j W)

/-- 参数表示高于底值加一的偏移。 -/
structure Index (k : ℕ) where
  val : ℕ → ℕ
  stable : ∃ m, ∀ ⦃i j⦄, m ≤ i → i ≤ j → liftAt i j (k+1+val i) = k+1+val j

variable {k i j : ℕ}

def const (k n : ℕ) : Index k := ⟨fun _ => n,k+1+n,fun _ _ a _ => if_pos a⟩
def plus (a : Index (k+1)) : Index k := by
  refine ⟨fun i => a.val i + 1,?_⟩
  obtain ⟨m,h⟩ := a.stable
  exact ⟨m,fun i j l s => by rw [show k+1+(a.val i+1)=k+1+1+a.val i by omega,h l s]; omega⟩

def nil (k : ℕ) : Family k := ⟨fun _ => empty,0,by rintro i j c t W _ _ rfl; rfl⟩

def skip (k : ℕ) : Family k where
  atSize _ := gap k
  stable := by
    refine ⟨0,?_⟩
    intro i j c t W _ le a b m
    obtain ⟨R,v,rfl⟩ := List.mem_map.mp m
    obtain ⟨S,s,rfl⟩ := List.mem_map.mp v
    have u := a (head S) (List.mem_map.mpr ⟨S,s,rfl⟩)
    have e : head (row i j S) = liftAt i j (head S) := by cases S <;> simp [row,head,liftAt]
    rw [e]; exact u.trans ((lift_strict le).id_le _)

def join (P Q : Family k) : Family k where
  atSize i := append (P.atSize i) (Q.atSize i)
  stable := by
    obtain ⟨m,h⟩ := P.stable
    obtain ⟨n,u⟩ := Q.stable
    refine ⟨m+n,?_⟩
    rintro i j c t W l s ⟨V,X,rfl,a,b⟩
    exact ⟨_,_,List.map_append,h (by omega) s a,by simpa [widen] using u (by omega) s b⟩

def root (a : Index k) (P : Family k) : Family k where
  atSize i := node (a.val i) (P.atSize i)
  stable := by
    obtain ⟨m,h⟩ := P.stable
    obtain ⟨n,u⟩ := a.stable
    refine ⟨m+n+k,?_⟩
    rintro i j c t W l s ⟨R,V,rfl,⟨D,B,b,rfl⟩,v⟩
    refine ⟨_,_,rfl,⟨row i j D,row i j B,?_,?_⟩,h (by omega) s v⟩
    · intro z e
      obtain ⟨y,d,rfl⟩ := List.mem_map.mp e
      change liftAt i j y.2 = k
      rw [b y d]; exact if_pos (by omega)
    simp only [row,List.map_append,List.map_cons,u (by omega) s]

def run (P : Family (k+2)) : Family k :=
  ⟨fun i => Strip.run (P.atSize i),by
    obtain ⟨m,h⟩ := P.stable
    exact ⟨m,fun _ _ _ _ _ l s a => h l s a⟩⟩

def bridge (P : Family (k+2)) (F : Family k) : Family k where
  atSize i := Strip.bridge (P.atSize i) (F.atSize i)
  stable := by
    obtain ⟨m,h⟩ := P.stable
    obtain ⟨n,u⟩ := F.stable
    refine ⟨m+n,?_⟩
    rintro i j c t W l s ⟨rfl,V,X,rfl,a,b⟩
    refine ⟨rfl,_,_,List.map_append,h (by omega) s a,?_⟩
    change (F.atSize j).fits _ _ _
    simpa [widen] using u (by omega) s b

def extra (k : ℕ) : Family k where
  atSize _ := Strip.extra k
  stable := by
    refine ⟨0,?_⟩
    rintro i j c t W _ s ⟨A,rfl,h⟩
    refine ⟨_,rfl,?_⟩
    have e : head (row i j A) = liftAt i j (head A) := by cases A <;> simp [row,head,liftAt]
    rw [e]; exact h.trans_le ((lift_strict s).id_le _)

noncomputable def copies (P : Family k) : ℕ → Family k
  | 0 => P
  | n+1 => join (copies P n) P

theorem copies_eq (P : Family k) (n i : ℕ) : (copies P n).atSize i = repeatF (P.atSize i) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [copies,join,repeatF,ih]

def Move (P Q : Family k) := ∃ m, ∀ i ≥ m, R5KVarySeed.Step (P.atSize i) (Q.atSize i)
def Save (P Q : Family k) := ∃ m, ∀ i ≥ m, R5KVarySeed.Reserve (P.atSize i) (Q.atSize i)

/-- 极限的每一支可以有独立的有限字母门槛。 -/
inductive Flex : Family k → O → Prop where
  | zero {P : Family k} : Flex P 0
  | up {P Q : Family k} {α : O} : Save P Q → Flex Q α → Flex P (Order.succ α)
  | lim {P : Family k} {α : O} (l : Order.IsSuccLimit α) (f : ℕ → O) (cof : ∀ β < α, ∃ n, β < f n)
      (points : ∀ n, Flex P (f n)) : Flex P α
  | via {P Q : Family k} {α : O} : Move P Q → Flex Q α → Flex P α
end R5KNextFixed
