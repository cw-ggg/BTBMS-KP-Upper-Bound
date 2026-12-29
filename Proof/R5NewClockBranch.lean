import R5NewClockHead

/-! 原 KB 程序在任意三类算术模型中失去归纳时的见证。
所有数、关系和实数都取自同一模型。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
noncomputable section
namespace R5NewClock
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Sentence R5AdmissibleRoot R5UpperKB.Machine
variable {M : Model} {c : Checker} (C : Parts c)

section Path
variable [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)

def Graph (f : M.N → M.N) := ∃ A, Reals M A ∧ ∀ i y, Descent.At M.pred A i y ↔ f i = y

theorem graph {f : M.N → M.N} (a : Geo.Fn R.M f)
    (cl : ∀ P, Geo.Ad R.M P → Reals M P) : Graph f := by
  let P := fun z => f (R.M.left z) = R.M.right z
  refine ⟨P,cl _ ((a.comp R.M.left_fn).eq R.M.right_fn),?_⟩
  intro i y
  rw [Descent.read R]
  simp only [P,R.M.fst,R.M.snd]

theorem beyond {x : M.N} (n : ∀ e, x ≠ num R.toRaw e) : ∀ e, num R.toRaw e < x := by
  intro e
  induction e with
  | zero =>
    have z : num R.toRaw 0 ≤ x := by rw [num,R.z]; exact R.M.zero x
    exact lt_of_le_of_ne z (n 0).symm
  | succ k ih =>
    apply lt_of_le_of_ne _ (n (k+1)).symm
    rw [num,R.s]
    exact le_of_not_gt (fun h => ih.not_ge (R.M.lt_next_iff.mp h))

def Through (f : M.N → M.N) := ∀ k, ∃ x, Guard R C x ∧ k ≤ Len C R x ∧
    ∀ i, i < k → Dig R C x i = f i

theorem fixed {f : M.N → M.N} (p : Through C R f) :
    Pass R C (f R.zero) ∧ ∀ i, Cert R C (f R.zero)
      (R.left (f (R.S (R.S (R.S i))))) (R.left (f (R.S (R.S i))))
      (R.right (f (R.S (R.S (R.S i))))) := by
  have step (i) : i < R.S i := by rw [R.s]; exact R.M.lt_next _
  constructor
  · obtain ⟨x,a,b,e⟩ := p (R.S R.zero)
    exact e _ (step _) ▸ a.2.1 (lt_of_lt_of_le (step _) b)
  intro i
  let j := R.S (R.S i)
  obtain ⟨x,a,b,e⟩ := p (R.S (R.S j))
  have m := step (R.S j)
  have n := (step j).trans m
  have k : i < R.S (R.S j) := (step i).trans ((step _).trans n)
  have l : R.zero ≤ i := by rw [R.z]; exact R.M.zero i
  have v := a.2.2.2 i (lt_of_lt_of_le k b) (lt_of_lt_of_le m b)
  rw [e _ (lt_of_le_of_lt l k),e _ m,e _ n] at v
  exact v

def BadHead (h : M.N) := Pass R C h ∧ ∃ P, Reals M P ∧
    Descent.Path M.pred (fun x y => ∃ b, Cert R C h x y b) P

theorem bad {f : M.N → M.N} (a : Geo.Fn R.M f) (p : Through C R f)
    (cl : ∀ P, Geo.Ad R.M P → Reals M P) : BadHead C R (f R.zero) := by
  obtain ⟨k,v⟩ := fixed C R p
  have l : Geo.Fn R.M R.left := by rw [R.fl]; exact R.M.left_fn
  have g : Geo.Fn R.M (fun i => f (R.S (R.S i))) := by
    rw [R.s]; exact a.comp R.M.idFn.succ.succ
  have d (i : M.N) : ∃ b, Cert R C (f R.zero) (R.left (f (R.S (R.S (R.M.S i)))))
      (R.left (f (R.S (R.S i)))) b := by
    rw [← R.s]
    exact ⟨_,v i⟩
  obtain ⟨P,b,t⟩ := Descent.graph R (l.comp g) (L:=fun x y => ∃ b, Cert R C (f R.zero) x y b) d
  exact ⟨k,P,cl _ b,t⟩
end Path

theorem failure (m : Numeric M)
    (n : ¬ Induct (Reals M) (M.pred (indexOf (implementation C).index))) :
    ∃ (_ : LinearOrder M.N) (_ : Zero M.N) (R : RawModel M.pred) (f : M.N → M.N),
      Geo.Fn R.M f ∧ Graph (M:=M) f ∧ Through C R f ∧ BadHead C R (f R.zero) := by
  letI := M.num
  obtain ⟨O,o,z,s,p,_⟩ := m.pa
  by_contra no
  apply n
  intro P hp prog
  obtain ⟨l,u,R,h⟩ := RawModel.of_raw O o z s p (m.ti_with hp)
  have ti : Geo.TI R.M (Cmp R C) := by
    apply Geo.GuardKB.of_noPath (Raw.admissible R (pr_guard C))
      (prog_fn R C.length) (fun a b => dig_fn R C a b)
    rintro ⟨f,a,k⟩
    have cl (U) (q : Geo.Ad R.M U) : Reals M U := by
      rw [Geo.Ad,h] at q
      exact m.closed hp q
    exact no ⟨l,u,R,f,a,graph R a cl,k,bad C R a k cl⟩
  have small : Geo.Ad R.M P := by
    rw [Geo.Ad,h]; exact Definable.predicate _ _
  rw [same C R] at prog
  exact ti P small prog

theorem linear (m : Numeric M) : IsStrictTotalOrder M.N (M.pred (indexOf (implementation C).index)) := by
  letI := M.num
  obtain ⟨O,o,z,s,p,_⟩ := m.pa
  obtain ⟨P,u⟩ := m.existsSet
  obtain ⟨_,_,R,_⟩ := RawModel.of_raw O o z s p (m.ti_with u)
  rw [same C R]
  exact R5UpperKB.Machine.linear R C

open Local Double
variable {D : Basis M} [OrderedBasis D] {W : Obj.Scope D} (A : Frame W)

theorem truth (t : History.TrueArithmetic M) : History.TrueArithmetic A.view := by
  intro p l σ η b
  apply (Formula.forget_real _ l.1 _ _ (fun _ => False) σ η).mpr
  exact (Formula.forget_real _ l.1 M.pred (Reals M) (fun _ => False) σ η).mp
    (t _ l σ η fun i => A.inherited (b i))

/-- 直接对环境实数最小化，工作域只需在自己的实数上证明归纳。 -/
theorem induct_back (m : Numeric M) (s : Obj.Schemas W 1)
    (i : Induct (Reals A.view) (A.view.pred (indexOf (implementation C).index)))
    (a : Sound c) : Induct (Reals M) (M.pred (indexOf (implementation C).index)) := by
  let P := H (implementation C) a
  have t := A.wo_back s (History.present_true A.numeric P (implementation C).primitive
    (linear C A.numeric) i)
  letI := M.num
  obtain ⟨R,_⟩ := m.pa
  intro X h g n
  exact (min_iff m _).mp t.2 X h (fun x _ k => g x (fun y l =>
    k y (History.universal_works R _) l)) n (History.universal_works R n)

end R5NewClock
