import R5NewClockSyntax

/-! 任意内部语法码的布尔、两类量词和原子查表方程。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewClock.Proof
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation
variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    {D : Basis M} [OrderedBasis D] {W : Scope D} (A : Frame W)
    {a g : Obj D} {X : Type} {τ : Input D X} {x : X}
    {U : Update D} {atom : X → Obj D → Obj D → Prop}

def updates (U : Update D) (b : Bool) (x : M.N) := U b (natObj D x)

structure Equations (a g : Obj D) (atom : Obj D → Obj D → Prop) (U : Update D) : Prop where
  atomic : ∀ k, k < 3 → ∀ r y, mem y a →
    (Sat D g (R.pair (num R k) r) y ↔ atom (natObj D (R.pair (num R k) r)) y)
  negation : ∀ p y, mem y a → (Sat D g (neg R p) y ↔ ¬Sat D g p y)
  conjunction : ∀ p q y, mem y a →
    (Sat D g (R.pair (num R 4) (R.pair p q)) y ↔ Sat D g p y ∧ Sat D g q y)
  quantifier : ∀ b x p y, mem y a → (Sat D g (ex R (tag b) x p) y ↔
    ∃ w, mem w a ∧ updates U b x y w ∧ Sat D g p w)

theorem pair_lt (t : History.TrueArithmetic M) (n : ℕ) (l : 0 < n) (x y : M.N) :
    x < R.pair (num R n) (R.pair x y) ∧ y < R.pair (num R n) (R.pair x y) := by
  have e := taller R t n l (R.pair x y)
  have p := R.left_le x y
  have q := R.right_le x y
  rw [R.less] at p q
  exact ⟨lt_of_le_of_lt (le_of_not_gt p) e,lt_of_le_of_lt (le_of_not_gt q) e⟩

theorem read (t : History.TrueArithmetic M)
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
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;> simp [digits R t]
  · intro j y m
    rw [neg,q _ _ y m,node,unpack_pair R A]
    simp [digits R t,earlier_iff R (taller R t 3 (by decide) j)]
  · intro i j y m
    have h := pair_lt R t 4 (by decide) i j
    rw [q _ _ y m,node,unpack_pair R A]
    simp [digits R t,unpack_pair R A,earlier_iff R h.1,earlier_iff R h.2]
  intro b i j y m
  have h := (pair_lt R t (tag b) (by cases b <;> decide) i j).2
  rw [ex,q _ _ y m,node,unpack_pair R A]
  cases b <;> simp [tag] at h ⊢ <;>
    simp [digits R t,unpack_pair R A,earlier_iff R h,updates]

include A in
theorem build (t : History.TrueArithmetic M) (s : Schemas W 1) (l : W.has a)
    (d : Atomic W τ atom) (u : ∀ b, LocalRow W (U b)) (b : Active W τ x) :
    ∃ g, W.has g ∧ Truth.Sheet a (node R A a atom U) x g ∧ Equations R a g (atom x) U := by
  obtain ⟨g,v,p⟩ := (Truth.equations A.nums l (node_rule R A l d u) b).solve s
  exact ⟨g,v,p,read R A t p⟩

end R5NewClock.Proof
