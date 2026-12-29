import R4TbmsReflect

/-! Locate a compulsory global return between two original addresses. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.R4Tbms
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested Further.Ferry
open scoped Ordinal
noncomputable section
variable {i j n : ℕ} {Y Z : Diagram} {α : Ordinal.{0}}

def Outside (n : ℕ) (Z : Diagram) : Prop :=
  ∀ α ≤ Tower.rank n, ¬ Grove.Built α Z ∧ ¬ Grove.Crowned α Z

theorem excludes_seeds (hn : 1 ≤ n) (h : Tower.rank (n+2) < R Z) : Outside n Z := by
  intro α ha
  obtain ⟨γ,l,b,c⟩ := grove_two hn ha
  exact ⟨fun g => (l.trans h).not_ge (b _ g),fun g => (l.trans h).not_ge (c _ g)⟩

/-- The witness is a literal continuation of Y, with a prescribed earlier
    Ferry row as a physical prefix. No choice of seed below stage n suffices. -/
def Between (i n : ℕ) (Y : Diagram) :=
  ∃ is : List ℕ, let Z := run op Y is
                 Gate Z ∧ row i <+: Z ∧ R (row i) < R Z ∧ Tower.rank (n+2) < R Z ∧
                 R Z < R Y ∧ Outside n Z

theorem locate (hn : 1 ≤ n) (lo : R (row i) ≤ Tower.rank n) (p : Path IBLP.D Y)
    (top : R Y ≤ R Next.Twin.first) (ret : Return Y (n+2)) : Between i n Y := by
  obtain ⟨is,g,l,h⟩ := ret
  have low := (lo.trans (Tower.increasing.monotone (show n ≤ n+2 by omega))).trans_lt l
  have path := p.trans ((sound030.ofPath p).paths.mp ⟨is,rfl⟩)
  exact ⟨is,g,row_prefix path i low.le (h.trans_le top),low,l,h,excludes_seeds hn l⟩

theorem between_rows (hn : 1 ≤ n) (lo : R (row i) ≤ Tower.rank n)
    (hi : Tower.rank (n+4) ≤ R (row j)) : Between i n (row j) :=
  locate hn lo (row_path _) (below _).le (row_reflect (n:=n+2) (by omega) _ hi)

theorem between_first (hn : 1 ≤ n) (lo : R (row i) ≤ Tower.rank n)
    (hi : Tower.rank (n+4) ≤ R Next.Twin.first) : Between i n Next.Twin.first :=
  locate hn lo first_path le_rfl (first_reflect (n:=n+2) (by omega) hi)

/-- A missing global obstruction after one paid row bounds the entire family. -/
theorem after_row (hn : 1 ≤ n) (lo : R (row i) ≤ Tower.rank n)
    (pay : ∀ Z, Path IBLP.D Z → R Z < R Next.Twin.first → row i <+: Z → Gate Z →
      ¬ Outside n Z) : R Next.Twin.first < Tower.rank (n+4) := by
  by_contra! high
  obtain ⟨is,g,pre,_,_,u,out⟩ := between_first hn lo high
  exact pay _ (first_path.trans ((sound030.ofPath first_path).paths.mp ⟨is,rfl⟩)) u pre g out

/-- Equality means that a global obstruction exists beyond every prescribed
    row and arbitrary finite seed stage, while every individual row is paid. -/
theorem equality_test : R Next.Twin.first = type Before ↔
    ∀ i, ∃ n, i+1 ≤ n ∧ R (row i) ≤ Tower.rank n ∧ Between i n Next.Twin.first := by
  constructor
  · intro eq i
    obtain ⟨m,h⟩ := Tower.exists_gt (((below i).trans_eq eq).trans_eq native_delta)
    let n := max m (i+1)
    have l : i+1 ≤ n := le_max_right _ _
    have r := h.le.trans (Tower.increasing.monotone (le_max_left m (i+1)))
    exact ⟨n,l,r,between_first (by omega) r (((Tower.below _).trans_eq native_delta.symm).trans_eq eq.symm).le⟩
  intro h
  refine le_antisymm ?_ ?_
  · rw [exact_first]
    apply Ordinal.iSup_le_iff.mpr
    intro i
    obtain ⟨n,_,u,_⟩ := h i
    exact u.trans ((Tower.below n).trans_eq native_delta.symm).le
  change tbmsType ≤ _
  rw [native_delta,Tower.delta]
  apply Ordinal.iSup_le_iff.mpr
  intro i
  obtain ⟨n,l,_,_,_,_,_,u,v,_⟩ := h i
  exact (Tower.increasing.monotone (show i ≤ n+2 by omega)).trans (u.trans v).le

set_option maxRecDepth 16384 in
theorem literal : let F := fromLimit 0 [2,1,1,1,1,1,1,1,2,3,0]
                  (R F < type Before ↔ ∃ n, 3 ≤ n ∧ ¬ Return F n) ∧
                  (R F = type Before ↔ Unbounded F ∧ ∀ i, ¬ Unbounded (op F (i+2))) ∧
                  (type Before < R F ↔ ∃ i, Unbounded (op F (i+2))) := by
  change let F := op (op top 3) 0
         (R F < type Before ↔ ∃ n, 3 ≤ n ∧ ¬ Return F n) ∧
         (R F = type Before ↔ Unbounded F ∧ ∀ i, ¬ Unbounded (op F (i+2))) ∧
         (type Before < R F ↔ ∃ i, Unbounded (op F (i+2)))
  simp only [first_address,Further.Ferry.actual]
  refine ⟨?_,first_eq,first_gt⟩
  rw [←not_le,first_iff_unbounded,Unbounded]
  push Not
  rfl

#print axioms literal
#print axioms excludes_seeds
#print axioms between_rows
#print axioms between_first
#print axioms after_row
#print axioms equality_test
end
end OrdinalBridge.TbmsLower.Higher.Multi.R4Tbms
