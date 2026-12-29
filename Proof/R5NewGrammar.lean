import R5NewClockEnv

/-! 原 checked 语法上的真表。只用原算术模型的配对公理和程序方程。
正标准标签对任意内部数严格增码，因而可直接使用已有的逐行构造。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewClock.Proof.Grammar
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R5UpperTranslation
open R5TranslateLeaves (PairLaw raw_unique num_pair num_lt num_inj)
variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)

/-- PA 的配对公式适用于原程序关系给出的任何同底 `RawModel`。 -/
theorem pairLaw (D : Basis M) : PairLaw R := by
  letI := M.num
  obtain ⟨T,_,_,_,_,h⟩ := D.B.ar.model.pa
  rwa [raw_unique T R.toRaw] at h

/-- 小于第二坐标时，标签增加一步对应于整个码恰好增加一步。 -/
theorem pair_step (law : PairLaw R) (a x : M.N) (h : R.S a < x) :
    R.pair (R.S a) x = R.S (R.pair a x) := by
  have k : a < R.S a := by rw [R.s]; exact R.M.lt_next _
  have f := (law (R.S a) x).1
  have e := (law a x).1
  rw [R.less] at f e
  rw [← f h,PA.Arithmetic.add_step,e (k.trans h)]

theorem taller (D : Basis M) (n : ℕ) (l : 0 < n) (x : M.N) :
    x < R.pair (num R n) x := by
  rcases lt_trichotomy x (num R n) with h|rfl|h
  · have b := R.left_le (num R n) x
    rw [R.less] at b
    exact h.trans_le (le_of_not_gt b)
  · rw [num_pair R (pairLaw R D),num_lt]
    exact lt_of_le_of_lt (Nat.right_le_pair 0 n) (Nat.pair_lt_pair_left n l)
  cases n with
  | zero => exact (lt_irrefl 0 l).elim
  | succ n =>
    have b := R.right_le (num R n) x
    rw [R.less] at b
    rw [R5UpperTranslation.num,pair_step R (pairLaw R D) _ _ h,R.s,R.M.lt_next_iff]
    exact le_of_not_gt b

theorem pair_lt (D : Basis M) (n : ℕ) (l : 0 < n) (x y : M.N) :
    x < R.pair (num R n) (R.pair x y) ∧ y < R.pair (num R n) (R.pair x y) := by
  have e := taller R D n l (R.pair x y)
  have p := R.left_le x y
  have q := R.right_le x y
  rw [R.less] at p q
  exact ⟨lt_of_le_of_lt (le_of_not_gt p) e,lt_of_le_of_lt (le_of_not_gt q) e⟩

variable {D : Basis M} [OrderedBasis D] {W : Scope D} (A : Frame W)
    {a g : Obj D} {X : Type} {τ : Input D X} {x : X}
    {U : Update D} {atom : X → Obj D → Obj D → Prop}

theorem digits {i j : ℕ} : natObj D (num R i) = natObj D (num R j) ↔ i=j :=
  (nat_inj D).eq_iff.trans (num_inj R).eq_iff

theorem read
    (p : Truth.Sheet a (node R A a atom U) x g) : Equations R a g (atom x) U := by
  have q (k r : M.N) (y : Obj D) (m : mem y a) :
      Sat D g (R.pair k r) y ↔ node R A a atom U x g (natObj D (R.pair k r)) y := by
    constructor
    · rintro ⟨z,_,j,h⟩
      exact ((p.1.read j).2.2.2 y m).mp h
    intro h
    obtain ⟨z,w,j⟩ := p.2 _ (nat_mem D (R.pair k r))
    exact ⟨_,w,j,((p.1.read j).2.2.2 y m).mpr h⟩
  constructor
  · intro k r j y m
    rw [q _ _ y m,node,unpack_pair R A]
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;> simp [digits R]
  · intro j y m
    rw [neg,q _ _ y m,node,unpack_pair R A]
    simp [digits R,earlier_iff R (taller R D 3 (by decide) j)]
  · intro i j y m
    have h := pair_lt R D 4 (by decide) i j
    rw [q _ _ y m,node,unpack_pair R A]
    simp [digits R,unpack_pair R A,earlier_iff R h.1,earlier_iff R h.2]
  intro b i j y m
  have h := (pair_lt R D (tag b) (by cases b <;> decide) i j).2
  rw [ex,q _ _ y m,node,unpack_pair R A]
  cases b <;> simp [tag] at h ⊢ <;>
    simp [digits R,unpack_pair R A,earlier_iff R h,updates]

include A in
theorem build (s : Schemas W 1) (l : W.has a)
    (d : Atomic W τ atom) (u : ∀ b, LocalRow W (U b)) (b : Active W τ x) :
    ∃ g, W.has g ∧ Truth.Sheet a (node R A a atom U) x g ∧ Equations R a g (atom x) U := by
  obtain ⟨g,v,p⟩ := (Truth.equations A.nums l (node_rule R A l d u) b).solve s
  exact ⟨g,v,p,read R A p⟩

end R5NewClock.Proof.Grammar
