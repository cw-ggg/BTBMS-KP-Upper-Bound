import R5KNextFixedPower
set_option autoImplicit false
noncomputable section
namespace R5KNextFixed
open R5KLowerRestart.Inner R5KVarySeed Ordinal
open R5KFairOverflow.Deep (clear)
open R5KFairLevels (O)
open R5KFairSpan (tower)
open Strip (cross readRun E limitE normalE)
variable {k : ℕ} {F : Family k} {P : Family (k+2)} {α : O}

theorem prefixFlex (P : Family (k+2)) (h : Flex F α) : Flex (bridge P F) α := by
  induction h with
  | zero => exact .zero
  | lim l f cf _ ih => exact .lim l f cf ih
  | via s _ ih =>
    obtain ⟨m,h⟩ := s
    apply Flex.via ⟨m,?_⟩ ih
    rintro d l i U W c t len pt le _ ⟨rfl,V,T,rfl,v,a⟩ g
    rw [← List.append_assoc] at g ⊢
    obtain ⟨Y,q,b,u⟩ := h d l (by simp; omega) (by omega) le_rfl (clear (by simp; omega)) a g
    exact ⟨_,⟨rfl,V,Y,rfl,v,q⟩,by rwa [← List.append_assoc],by rwa [← List.append_assoc]⟩
  | up s _ ih =>
    obtain ⟨m,h⟩ := s
    apply Flex.up ⟨m,?_⟩ ih
    rintro d l i U W c t len pt le _ ⟨rfl,V,T,rfl,v,a⟩ g
    rw [← List.append_assoc] at g ⊢
    obtain ⟨Y,R,q,⟨D,B,p,rfl⟩,b,u⟩ := h d l (by simp; omega) (by omega) le_rfl (clear (by simp; omega)) a g
    obtain ⟨A,x,z,e⟩ := cross len pt (readRun v) p (Nat.lt_succ_self k) b
    exact ⟨_,A,⟨rfl,V,Y,rfl,v,q⟩,x,by rwa [← List.append_assoc],by rw [← List.append_assoc]; exact e.trans u⟩

abbrev strip (a : Index (k+1)) (P : Family (k+2)) := root (plus a) (run P)

noncomputable def stack (a : Index (k+1)) (P : Family (k+2)) : ℕ → Family k
  | 0 => join (join (strip a P) (extra k)) (skip k)
  | n+1 => root (plus a) (bridge P (root (const k 0) (join (skip k) (stack a P n))))

theorem stack_eq (a : Index (k+1)) (P : Family (k+2)) (n i : ℕ) :
    (stack a P n).atSize i = Strip.stack (a.val i) (P.atSize i) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [stack,root,bridge,join,ih,Strip.stack]; rfl

theorem stackFlex {a : Index (k+1)} (h : Flex (strip a P) α) (n : ℕ) :
    ∃ y, tower n (α+α) ≤ y ∧ Flex (stack a P n) y := by
  induction n with
  | zero =>
    let T := join (strip a P) (extra k)
    have g : Flex T (α+α) := .via ⟨0,fun _ _ => Strip.twice _⟩ (h.add h)
    exact ⟨_,le_rfl,.via ⟨0,fun _ _ => tail _ _⟩ g⟩
  | succ n ih =>
    obtain ⟨y,l,ih⟩ := ih
    have u := power _ unit ((Flex.zero (P:=skip k)).add ih)
    rw [zero_add] at u
    have r := power _ (highUnit a) (prefixFlex P u)
    exact ⟨_,((isNormal_opow one_lt_omega0).strictMono.monotone l).trans
      ((isNormal_opow one_lt_omega0).strictMono.id_le _),r⟩

/-- 任一稳定的高头，在同一套复制规则下把子森林高度送到 ε 枚举。 -/
theorem enumerate (a : Index (k+1)) (h : Flex P α) : Flex (strip a P) (E α) := by
  induction h with
  | zero => exact epsilon a _
  | up s _ ih =>
    obtain ⟨m,v⟩ := s
    choose f lo g using stackFlex ih
    apply Flex.lim (limitE _) f _ (fun n => .via ⟨m,?_⟩ (g n))
    · intro x l
      obtain ⟨n,e⟩ := Strip.towers (j:=0) (by simpa [Strip.advance] using l)
      exact ⟨n,e.trans_le (by simpa [Strip.advance] using lo n)⟩
    intro i b
    rw [stack_eq]
    exact Strip.unfoldStrip (v i b) n
  | via s _ ih =>
    obtain ⟨m,v⟩ := s
    apply Flex.via ⟨m,?_⟩ ih
    intro i l
    apply Step.node
    exact fun len pt _ _ => v i l len pt le_rfl (clear len)
  | lim l f cf _ ih =>
    refine .lim (limitE _) (fun n => E (f n)) ?_ ih
    intro y lt
    obtain ⟨z,b,d⟩ := (normalE.lt_iff_exists_lt l).mp lt
    obtain ⟨n,q⟩ := cf z b
    exact ⟨n,d.trans (normalE.strictMono q)⟩

#print axioms enumerate
end R5KNextFixed
