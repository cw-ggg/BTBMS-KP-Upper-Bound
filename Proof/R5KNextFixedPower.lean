import R5KNextFixedFamily
set_option autoImplicit false
noncomputable section
namespace R5KNextFixed
open R5KLowerRestart.Inner R5KVarySeed Ordinal
open R5KFairOverflow (Forest Low append)
open R5KFairOverflow.Deep (node gap path theta level pos limit cof nextLevel)
open R5KFairLevels (O)
variable {k : ℕ} {X Y F : Family k} {α β : O}

theorem Flex.add (p : Flex X α) (q : Flex Y β) : Flex (join X Y) (α + β) := by
  induction q with
  | zero => rw [add_zero]; exact .via ⟨0,fun _ _ => tail _ _⟩ p
  | up s _ ih =>
    obtain ⟨m,h⟩ := s
    rw [show ∀ b : O, α + Order.succ b = Order.succ (α + b) from fun b => (add_assoc α b 1).symm]
    exact .up ⟨m,fun i l => Reserve.left (h i l) _⟩ ih
  | via s _ ih =>
    obtain ⟨m,h⟩ := s
    exact .via ⟨m,fun i l => Step.left (h i l) _⟩ ih
  | @lim v γ l f cf _ ih =>
    refine .lim (isSuccLimit_add _ l) (fun n => α + f n) ?_ ih
    intro b lt
    obtain ⟨c,a,e⟩ := ((isNormal_add_right α).lt_iff_exists_lt l).mp lt
    obtain ⟨n,b'⟩ := cf c a
    exact ⟨n,e.trans ((isNormal_add_right α).strictMono b')⟩

theorem Flex.many (p : Flex F α) (n : ℕ) : Flex (copies F n) (α * ((n+1 : ℕ) : O)) := by
  induction n with
  | zero => simpa [copies] using p
  | succ n ih => rw [R5KFairCompile.castNext (n+1),Ordinal.mul_succ]; exact ih.add p

theorem power (a : Index k) (base : ∀ F : Family k, Flex (root a F) 1)
    (h : Flex F α) : Flex (root a F) (omega0 ^ α) := by
  induction h with
  | zero => rw [opow_zero]; exact base _
  | via s _ ih =>
    obtain ⟨m,u⟩ := s
    exact .via ⟨m,fun i l => Step.node _ (u i l)⟩ ih
  | @lim F β l f cf _ ih =>
    refine .lim (isSuccLimit_opow one_lt_omega0 l) (fun n => omega0 ^ f n) ?_ ih
    intro x lt
    obtain ⟨z,u,b⟩ := ((isNormal_opow one_lt_omega0).lt_iff_exists_lt l).mp lt
    obtain ⟨n,q⟩ := cf z u
    exact ⟨n,b.trans ((isNormal_opow one_lt_omega0).strictMono q)⟩
  | @up F G β s _ ih =>
    obtain ⟨m,u⟩ := s
    rw [opow_succ]
    have p := opow_pos β omega0_pos
    refine .lim (isSuccLimit_mul_right p isSuccLimit_omega0)
      (fun n => omega0 ^ β * ((n+1+1 : ℕ) : O)) ?_ (fun n => .via ⟨m,?_⟩ (ih.many (n+1)))
    · intro x lt
      obtain ⟨z,l,b⟩ := ((isNormal_mul_right p).lt_iff_exists_lt isSuccLimit_omega0).mp lt
      obtain ⟨n,rfl⟩ := lt_omega0.mp l
      exact ⟨n,b.trans ((isNormal_mul_right p).strictMono (Nat.cast_lt.mpr (by omega)))⟩
    intro i l
    rw [copies_eq]; exact Reserve.copy _ (u i l) _

theorem unit (F : Family k) : Flex (root (const k 0) F) 1 := by
  rw [← show Order.succ (0 : O) = 1 from zero_add _]
  apply Flex.up (Q:=nil k) ⟨0,?_⟩ .zero
  rintro z _ i U W c t len pt le _ ⟨R,V,rfl,r,_⟩ g
  rw [← List.singleton_append,← List.append_assoc] at g ⊢
  refine ⟨[],R,rfl,r,?_⟩
  rw [List.append_nil]
  exact ⟨erase g (by simp; omega),prefix_le i (by simp) V⟩

noncomputable def chain (k : ℕ) : ℕ → Family k
  | 0 => nil k
  | n+1 => root (const k 0) (join (skip k) (chain k n))

theorem chain_eq (n i : ℕ) : (chain k n).atSize i = path k 0 n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [chain,root,const,join,skip,path,ih]

theorem chainFlex (n : ℕ) : Flex (chain k n) (level 0 n) := by
  induction n with
  | zero => exact .zero
  | succ n ih =>
    rw [nextLevel,theta,one_mul,chain]
    apply power _ unit
    simpa only [zero_add] using (Flex.zero (P:=skip k)).add ih

theorem cutPath (a : Index (k+1)) (n : ℕ) : Move (root (plus a) F) (chain k (n+1)) := by
  refine ⟨0,?_⟩
  intro d _
  rw [chain_eq]
  rintro i U W c t len pt le hi ⟨R,V,rfl,⟨P,B,p,rfl⟩,_⟩ g
  rw [← List.singleton_append,← List.append_assoc] at g ⊢
  have src := erase g (by simp; omega)
  let Q := P ++ [(c,k+1+0)]
  have lt : k+1+0 < k+1+(plus a).val d := by change k+1+0 < k+1+(a.val d+1); omega
  have cut : History i (U ++ blocks U c Q (n+1)) :=
    .cut (P:=P) (B:=B) src (by omega) lt (fun x m => by rw [p x m]; omega) (by omega)
  refine ⟨_,R5KFairOverflow.Deep.pathFits len le hi p (n+1),cut,?_⟩
  apply le_trans _ (prefix_le i (by simp) V)
  rw [blocks,List.range_succ_eq_map,List.flatMap_cons,Nat.zero_mul]
  rw [show push c 0 (P ++ [(c,k+1+0)]) = P ++ [(c,k+1+0)] by simp [push,QB.shift],
    List.append_assoc P,List.singleton_append,List.cons_append]
  exact (Strip.less (by omega) lt _ _ _ _ _).le

theorem highUnit (a : Index (k+1)) (F : Family k) : Flex (root (plus a) F) 1 := by
  apply Flex.via (cutPath a 0)
  exact unit _

theorem epsilon (a : Index (k+1)) (F : Family k) : Flex (root (plus a) F) (Strip.E 0) := by
  rw [← Nat.cast_zero,Strip.finite]
  exact .lim (limit 0) (fun n => level 0 (n+1)) (fun _ l => cof l)
    (fun n => .via (cutPath a n) (chainFlex (n+1)))

#print axioms epsilon
end R5KNextFixed
