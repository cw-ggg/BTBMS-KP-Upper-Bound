import OrdinalBridge.Cuts

/-! Exact description of the possible first seven rows, using actual diagrams. -/
set_option autoImplicit false
namespace OrdinalBridge
open IBLP IBLP.WF030

variable {T X Y : Diagram} {i j : Nat}

def Inside (X : Diagram) : Prop :=
  Standard X ∧ keys U < keys X ∧ keys X < keys (op D 2)

def InCell (X : Diagram) (i : Nat) : Prop :=
  1 ≤ i ∧ i ≤ 36 ∧ keys (cut i) ≤ keys X ∧ keys X < keys (cut (i-1))

theorem Inside.path (h : Inside X) : Path D X := by
  have k := h.2.2
  rw [←endpoints.2.2] at k
  exact (initial030 X).mp ⟨h.1,List.le_trans (List.le_of_lt k)
    (path_le (reachable 0 (by decide)))⟩

theorem bracket (b : j ≤ 37) (l : keys (cut j) ≤ keys X) (r : keys X < keys (cut 0)) :
    ∃ i, 1 ≤ i ∧ i ≤ j ∧ keys (cut i) ≤ keys X ∧ keys X < keys (cut (i-1)) := by
  induction j with
  | zero => exact (l r).elim
  | succ j ih =>
    by_cases u : keys X < keys (cut j)
    · exact ⟨j+1,by omega,Nat.le_refl _,l,u⟩
    obtain ⟨i,a,c,d,e⟩ := ih (by omega) u
    exact ⟨i,a,by omega,d,e⟩

theorem index_contra (a : InCell X i) (b : InCell Y j) (le : keys X ≤ keys Y) : j ≤ i := by
  rcases Nat.lt_or_ge i j with h|h
  · have u : keys (cut i) ≤ keys Y := List.le_trans a.2.2.1 le
    have g : keys (cut i) < keys (cut (j-1)) := List.lt_of_le_of_lt u b.2.2.2
    by_cases e : i=j-1
    · rw [e] at g; exact (List.lt_irrefl _ g).elim
    have jb := b.2.1
    exact (List.lt_asymm g (lower (by omega : i < j-1) (by omega))).elim
  exact h

theorem select (p : Inside T) : ∃ i, InCell T i := by
  have h := p.2.1
  have k := p.2.2
  rw [←endpoints.2.2] at k
  have l : keys (cut 36) ≤ keys T := by
    by_cases w : keys T < keys (cut 36)
    · have u : Path (cut 36) T := toward (reachable 36 (by decide)) p.path (List.le_of_lt w)
      rcases unroll u with e|⟨_,n,d⟩
      · rw [e] at w; exact (List.lt_irrefl _ w).elim
      rw [op, if_pos (Or.inr (by decide : (active (cut 36)).pivot = 0))] at d
      change Path U T at d
      rcases pathCases d with e|e
      · rw [e] at h; exact (List.lt_irrefl _ h).elim
      exact (List.lt_asymm h ((sound030.ofPath (reachable 37 (by decide))).down e).2).elim
    exact w
  exact bracket (by decide) l k

theorem at_middle (p : Path D X) (l : keys P ≤ keys X) (r : keys X < keys (cut 18)) :
    X = P := by
  have t := toward (reachable 18 (by decide)) p (List.le_of_lt r)
  rcases unroll t with e|⟨_,n,d⟩
  · rw [e] at r; exact (List.lt_irrefl _ r).elim
  rw [op,if_pos (Or.inr (by decide : (active (cut 18)).pivot = 0))] at d
  change Path P X at d
  rcases pathCases d with e|e
  · exact e.symm
  exact (l ((sound030.ofPath (reachable 19 (by decide))).down e).2).elim

theorem prefix7 (p : Path D X) (s : InCell X i) : X.take 7 = cut i := by
  obtain ⟨a,b,l,h⟩ := s
  by_cases m : i = 19
  · subst i; rw [at_middle p l h]; rfl
  have t : cut i <+: X := by
    have v := hop (by omega : i-1 < 37)
    rw [Nat.sub_add_cancel a] at v
    exact cell (reachable (i-1) (by omega)) p v l h
  have len : (cut i).length = 7 := by
    have w := lengths ⟨i,by omega⟩
    change (cut i).length = (if i = 19 ∨ i = 37 then 6 else 7) at w
    rw [w,if_neg (by omega)]
  simpa only [len] using (List.prefix_iff_eq_take.mp t).symm

theorem cut_inj (a : i ≤ 37) (b : j ≤ 37) (e : cut i = cut j) : i = j := by
  have u := (path_exact a b).mp (e ▸ Path.here (cut i))
  have v := (path_exact b a).mp (e.symm ▸ Path.here (cut j))
  omega

theorem realized (a : 1 ≤ i) (b : i ≤ 36) : Inside (cut i) ∧ InCell (cut i) i := by
  refine ⟨⟨(actual i (by omega)).1,lower (j:=37) (by omega) (by decide),?_⟩,
    a,b,List.le_refl _,lower (by omega) (by omega)⟩
  rw [←endpoints.2.2]
  exact lower a (by omega)

/-- A global classification, including a converse for every table entry. -/
theorem exact_cells (p : Inside X) :
    (∃ i, InCell X i) ∧
    (∀ i, InCell X i ↔ 1 ≤ i ∧ i ≤ 36 ∧ X.take 7 = cut i) ∧
    (∀ i j, InCell X i → InCell X j → i = j) := by
  obtain ⟨k,t⟩ := select p
  refine ⟨⟨k,t⟩,?_,?_⟩
  · intro i
    constructor
    · exact fun w => ⟨w.1,w.2.1,prefix7 p.path w⟩
    rintro ⟨_,b,h⟩
    rw [cut_inj (Nat.le.step b) (Nat.le.step t.2.1) (h.symm.trans (prefix7 p.path t))]
    exact t
  intro i j u v
  exact Nat.le_antisymm (index_contra v u (List.le_refl _)) (index_contra u v (List.le_refl _))

/-- If a strictly ascending family remains in the window, its first seven
    rows eventually stabilize. At the middle point six rows suffice only once. -/
theorem stabilize (x : Nat → Diagram) (p : ∀ n, Inside (x n))
    (s : ∀ m n, m < n → keys (x m) < keys (x n)) :
    ∃ i N, 1 ≤ i ∧ i ≤ 36 ∧ i ≠ 19 ∧ ∀ m, N ≤ m → (x m).take 7 = cut i := by
  have w (i : Nat) (e : ∃ n, InCell (x n) i) :
      ∃ j N, InCell (x N) j ∧ ∀ k t, InCell (x t) k → j ≤ k := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      obtain ⟨n,h⟩ := e
      by_cases g : ∃ k, k < i ∧ ∃ t, InCell (x t) k
      · obtain ⟨k,b,v⟩ := g; exact ih k b v
      exact ⟨i,n,h,fun k t a => Nat.le_of_not_gt (fun b => g ⟨k,b,t,a⟩)⟩
  obtain ⟨i,t⟩ := select (p 0)
  obtain ⟨j,N,h,least⟩ := w i ⟨0,t⟩
  have stable (m : Nat) (b : N ≤ m) : InCell (x m) j := by
    obtain ⟨k,r⟩ := select (p m)
    rcases Nat.lt_or_ge N m with v|v
    · have eq := Nat.le_antisymm (index_contra h r (List.le_of_lt (s N m v))) (least k m r)
      rwa [←eq]
    rw [show m=N by omega]; exact h
  refine ⟨j,N,h.1,h.2.1,?_,fun m b => prefix7 (p m).path (stable m b)⟩
  intro e; subst j
  have r := stable (N+1) (Nat.le_succ _)
  have a := s N (N+1) (Nat.lt_succ_self _)
  rw [at_middle (p N).path h.2.2.1 h.2.2.2, at_middle (p (N+1)).path r.2.2.1 r.2.2.2] at a
  exact List.lt_irrefl _ a

#print axioms exact_cells
#print axioms realized
#print axioms stabilize
end OrdinalBridge
