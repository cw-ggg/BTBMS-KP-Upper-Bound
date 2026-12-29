import OneYTruth.PairPTO.Canonical
set_option autoImplicit false
noncomputable section
namespace R5KIndexedHost
open Ordinal OneY.PairPTO OneY.RootIndexed

abbrev O := Ordinal.{0}

def level : ℕ → O → O :=
  Nat.rec (motive := fun _ => O → O) (fun x => omega0 ^ x) (fun _ f => deriv f)

theorem normal (k : ℕ) : Order.IsNormal (level k) := by
  cases k with
  | zero => exact isNormal_opow one_lt_omega0
  | succ k => exact isNormal_deriv _

section
variable {X : Type} {L : X → X → Prop} {r k : ℕ} (W : Pair r L) {t x b s : X}

def Diag (k : ℕ) (x b : X) := ∀ j < k, W.rel j x x b

variable [IsWellOrder X L]

/-- 两点图固定 s，移动 x，同时保留所有低层对角终边。 -/
theorem reflect (c : W.rel k t x b) (d : Diag W k x b) (l : L s t) :
    ∃ y, L y x ∧ W.rel k s y x ∧ Diag W k y x := by
  have sx : L s x := (W.shape c).2.1.elim (fun e => e ▸ l) (fun h => _root_.trans l h)
  let G : Diagram := ⟨2,[],by simp⟩
  let f : ℕ → X := fun i => if i = 0 then s else x
  let a : TopAtom := ⟨k,0,1⟩
  let low : ℕ → TopAtom := fun j => ⟨j,1,1⟩
  let needs := a :: (List.range k).map low
  have mem (u) : u ∈ needs ↔ u = a ∨ ∃ j < k, low j = u := by simp [needs]
  have rep : Representation L (fun _ => True) W.rel G f := by
    refine ⟨fun _ _ => trivial,?_,by simp [G]⟩
    intro i j ij h
    change j < 2 at h
    rw [show i = 0 by omega,show j = 1 by omega]
    exact sx
  have bounded : Bounded L G.size f b := by
    intro i _
    unfold f
    have xb := (W.shape c).2.2
    split
    · exact _root_.trans sx xb
    · exact xb
  have valid : ∀ u ∈ needs, u.Valid G.size := by
    intro u h
    rcases (mem u).mp h with rfl | ⟨j,_,rfl⟩ <;> simp [TopAtom.Valid,a,low,G]
  have adm : ∀ u ∈ needs, Admissible L k 1 t f u := by
    intro u h
    rcases (mem u).mp h with rfl | ⟨j,hj,rfl⟩
    · exact .inr ⟨rfl,Nat.zero_lt_succ _,l⟩
    · exact .inl hj
  have holds : ∀ u ∈ needs, u.Holds W.rel f b := by
    intro u h
    rcases (mem u).mp h with rfl | ⟨j,hj,rfl⟩
    · exact W.weaken l c
    · exact d j hj
  obtain ⟨g,_,fix,under,out⟩ := W.reflect G 1 k t b f needs (by decide) rep trivial bounded c valid adm holds
  have edge : W.rel k (g 0) (g 1) x := out a (by simp [needs])
  rw [fix 0 (by decide)] at edge
  exact ⟨g 1,under 1 (by decide),edge,fun j h => out (low j) ((mem _).mpr (.inr ⟨j,h,rfl⟩))⟩

/-- 低层给出不动点，高一层的根位置给出它在不动点枚举中的下界。 -/
theorem indexed {F : O → O} (n : Order.IsNormal F)
    (fixed : ∀ u v, Diag W k u v → F (typein L u) = typein L u)
    (c : W.rel k t x b) (d : Diag W k x b) : deriv F (typein L t) ≤ typein L x := by
  induction t using (IsWellFounded.wf (r:=L)).induction generalizing x b with
  | h t ih =>
    obtain ⟨i,eq⟩ := (mem_range_deriv n).mpr (fixed x b d)
    rw [← eq]
    apply (isNormal_deriv F).strictMono.monotone
    by_contra! l
    obtain ⟨s,e⟩ := typein_surj L (l.trans (typein_lt_type L t))
    have st := (typein_lt_typein L).mp (e.trans_lt l)
    obtain ⟨y,yx,a,h⟩ := reflect W c d st
    have p := ih s st a h
    rw [e,eq] at p
    exact ((typein_lt_typein L).mpr yx).not_ge p

theorem fixed (d : Diag W (k+1) x b) : level k (typein L x) = typein L x := by
  induction k generalizing x b with
  | zero => exact W.fixed (d 0 (by decide))
  | succ k ih =>
    have l := indexed W (normal k) (fun _ _ h => ih h) (d (k+1) (Nat.lt_succ_self _))
      (fun j a => d j (Nat.lt_succ_of_lt a))
    exact le_antisymm l (normal (k+1)).strictMono.le_apply
end

/-- 在整个 1-Y 序型内，任意有限层共同不动点共尾。 -/
theorem common (k : ℕ) {x : O} (h : x < alpha) :
    ∃ y, x < y ∧ y < alpha ∧ ∀ j ≤ k, level j y = y := by
  obtain ⟨m,a⟩ := (alpha_cofinal k x).mp h
  let r := m+k
  let W := Sparse.pair (r+1)
  obtain ⟨u,l,⟨U⟩⟩ := W.restriction Sparse.lt_trans
  have small : kappa r ≤ typein Sparse.lt u := by
    change Pair r (Subrel Sparse.lt (fun x => Sparse.lt x u)) at U
    exact kappa_minimal U
  refine ⟨typein Sparse.lt W.left, (a.trans_le ((kappa_bounds r).1.trans small)).trans
    ((typein_lt_typein Sparse.lt).mpr l),?_,?_⟩
  · exact (typein_lt_type Sparse.lt W.left).trans ((kappa_bounds (r+1)).2.trans (rho_lt_alpha _))
  intro j hj
  exact fixed W (b:=W.right) (fun i hi => W.initial i (by unfold r; omega))

#print axioms common
end R5KIndexedHost
