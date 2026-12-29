import R5KFairCompileRoot

/-! A finite stack of registered controls. The entry just spent is the
actual pivot. Earlier entries are carried as internal edges. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairCompile
open R5KLowerGap R5KLowerRestart.FairRun R5KWorlds Tag
open OmegaY.PTO.Gap

noncomputable def Stack (w : World) : X → List ℕ → Prop
  | _, [] => True
  | y, q :: s => ∃ x, Pre w y x ∧ q ≤ w.L ∧ Edge q x y ∧ Stack w x s
abbrev Cash (w : World) := Stack w w.d.val

variable {w v : World} {x y c : X} {f : X → X} {s : List ℕ} {q r : ℕ}
  {B : Body} {o : OrderD} {ρ : Valuation} {t : Tag}

theorem Stack.map (p : Place w v y f) (j : Pre w y x) (a : Stack w x s) : Stack v (f x) s := by
  induction s generalizing x with
  | nil => trivial
  | cons q s ih =>
    obtain ⟨z,m,l,e,h⟩ := a
    exact ⟨_,subplace p j m,l.trans p.reg,p.inside (earlier j m) j l e,ih (earlier j m) h⟩

theorem Stack.future (a : Stack w c s) (h : Future w v c f) : Cash v s := by
  cases s with
  | nil => trivial
  | cons q s =>
    obtain ⟨z,m,l,e,k⟩ := a
    exact ⟨_,whole (h.mem m),l.trans h.reg,h.terminal m l e,k.map h.toPlace m⟩

theorem replicate (e : Edge q w.d.val y) (l : w.d.val < y) (small : r < q) (reg : r ≤ w.L)
    (a : Cash w s) (n : ℕ) : ∃ v, Keep w v q id ∧ v.d = w.d ∧ v.A = w.A ∧
      Cash v (List.replicate n r ++ s) := by
  induction n with
  | zero =>
    exact ⟨w,⟨⟨fun h => h.1,fun _ _ h => h,fun _ => le_rfl,Finset.Subset.refl _,le_rfl,
      fun _ _ _ e => e⟩,fun _ _ _ e => e⟩,rfl,rfl,a⟩
  | succ n ih =>
    obtain ⟨u,k,d,b,t⟩ := ih
    obtain ⟨z,j,ed,late,copy⟩ := Graph.place batches e l (prices small) (lower e small.le)
      u.S (by rw [← d]; exact u.below) (Finset.range (u.L+1))
    let v : World := ⟨w.d,insert z u.S,by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl|h; exact j; exact (late _ h).trans j,u.A,u.L⟩
    have ins : u.S ⊆ v.S := fun _ h => Finset.mem_insert_of_mem h
    have p : Place u v u.d.val id := ⟨fun h => ins h.1,fun _ _ h => h,fun _ => le_rfl,
      Finset.Subset.refl _,le_rfl,fun _ _ _ e => e⟩
    have g : Keep w v q id :=
      ⟨⟨fun h => ins (k.mem h),k.mono,k.left,k.nums,k.reg,k.inside⟩,fun _ _ _ e => e⟩
    refine ⟨v,g,rfl,b,?_⟩
    rw [List.replicate_succ,List.cons_append]
    refine ⟨z,⟨Finset.mem_insert_self ..,j⟩,reg.trans g.reg,ed,?_⟩
    generalize List.replicate n r ++ s = rest at t ⊢
    cases rest with
    | nil => trivial
    | cons i rest =>
      obtain ⟨x,hx,low,edge,tail⟩ := t
      rw [d] at edge
      exact ⟨x,⟨ins hx.1,late _ hx.1⟩,low,copy _ hx.1 _ (Finset.mem_range.mpr
        (Nat.lt_succ_of_le low)) edge,tail.map p hx⟩

theorem refill (z : Lose o ρ w) (a : Cash w (q::s)) (small : r < q) (n : ℕ) :
    ∃ v, Lose o ρ v ∧ Cash v (List.replicate n r ++ s) ∧
      ∀ b a, H B o ρ w (num b a) → fee (num b a) < q → H B o ρ v (num b a) := by
  obtain ⟨c,m,_,e,tail⟩ := a
  obtain ⟨u,f,k,h,d,b,l⟩ := reflect m.1 e r
  have ed : Edge q u.d.val w.d.val := by rwa [d]
  obtain ⟨v,p,eq,same,paid⟩ := replicate ed (d.trans_lt m.2) small l (tail.future h) n
  refine ⟨v,z.down (eq.le.trans h.lt.le) (same.trans b),paid,?_⟩
  intro i a h' cheap
  have mid : H B o ρ u (num i a) := h'.carry k cheap
  exact mid.carry p cheap

theorem spend (l : Lose o ρ w) (pay : Cash w (q::s)) (lt : r < q) (low : fee t < r) :
    ∃ v f, Down o ρ w v q r f ∧ Cash v s ∧
      (H B o ρ v (move f t) ∨ ¬duty B v (H B o ρ v) (move f t)) := by
  obtain ⟨c,m,_,e,tail⟩ := pay
  obtain ⟨v,f,x,a,h,follow⟩ := freshAt m.1 e lt
  by_cases d : ∀ u g, Future v u x g → Lose o ρ u → duty B u (H B o ρ u) (move g (move f t))
  · refine ⟨v,f,⟨a.toKeep,l.down a.lt.le a.same,a.paid⟩,tail.future h,.inl ?_⟩
    rw [holds,fee_move]
    exact ⟨x,a.memx,low.le.trans a.registered,lower a.edge low.le,d⟩
  push Not at d
  obtain ⟨u,g,j,lv,bad⟩ := d
  obtain ⟨p,k⟩ := a.follow j
  rw [move_comp] at bad
  exact ⟨u,_,⟨p,lv,k⟩,tail.future (follow j),.inr bad⟩
end R5KFairCompile
