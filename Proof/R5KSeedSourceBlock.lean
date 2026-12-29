import R5KSeedSourceCode

/-! 固定关系编号，域编号随原程序和所选标签而变。 -/
set_option autoImplicit false
noncomputable section
namespace R5KSeedSource
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration Geo OmegaY.PTO Gap
open Nat.Partrec (Code)

def relation := indexOf (both (agree (.comp .left .left) (.comp .left .right))
  (.comp machine (.pair (.comp .left .left) (.pair (.comp .right .left) (.comp .right .right)))))

def compareAt (a : ℕ) (c : Code) := agree (.comp machine (.pair (.const a) .id)) c

def domain (a : ℕ) (c : Code) := some (indexOf (both (agree (.comp .left .left) (.const a))
  (.comp (verify (both (compareAt a c) (.comp (compareAt a c) (.pair .right .left))))
    (.pair (.comp .right .left) (.comp .succ (.comp .right .left))))))

variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

abbrev num (a : ℕ) := Sentence.num R.toRaw a

theorem constant (a : ℕ) (x : N) : R.run (.const a) x (num R a) := by
  rw [← R.graph,Sentence.graph_const R.toRaw]

theorem tests (c d : Code) {x u v : N} (h : R.run c x u) (g : R.run d x v) :
    R.run (agree c d) x R.one ↔ u = v := by
  rw [agree_iff]; simp only [R.run_iff h,R.run_iff g,exists_eq_left]

theorem edge (a b i j : N) : W relation (R.pair a i) (R.pair b j) ↔
    a = b ∧ R.run machine (R.pair a (R.pair i j)) R.one := by
  have l := R.left_eval (R.pair a i) (R.pair b j)
  have r := R.right_eval (R.pair a i) (R.pair b j)
  have p := (R.comp_eval l).mpr (R.left_eval a i)
  have q := (R.comp_eval r).mpr (R.left_eval b j)
  have s := (R.comp_eval l).mpr (R.right_eval a i)
  have t := (R.comp_eval r).mpr (R.right_eval b j)
  rw [relation,R.test]
  exact (both_iff R _ _ _).trans (and_congr (tests R _ _ p q)
    (R.comp_eval (R.pair_eval p (R.pair_eval s t))))

def matchesAt (a : ℕ) (c : Code) (i j : N) :=
  ∃ v, R.run machine (R.pair (num R a) (R.pair i j)) v ∧ R.run c (R.pair i j) v

theorem compared (a : ℕ) (c : Code) (i j : N) : R.run (compareAt a c) (R.pair i j) R.one ↔
    matchesAt R a c i j := by
  rw [compareAt,agree_iff]
  exact exists_congr fun _ => and_congr_left' (R.comp_eval
    (R.pair_eval (constant R a (R.pair i j)) (identity_run R _)))

theorem admitted (a : ℕ) (c : Code) (b i : N) :
    Descent.inside W (domain a c) (R.pair b i) ↔ b = num R a ∧
      ∀ j, j ≤ i → matchesAt R a c i j ∧ matchesAt R a c j i := by
  let x := R.pair b i
  have l := R.left_eval x x
  have p := (R.comp_eval l).mpr (R.left_eval b i)
  have s := (R.comp_eval l).mpr (R.right_eval b i)
  have t := (R.comp_eval s).mpr ((R.succ_eq i _).mpr rfl)
  simp only [domain,Descent.inside,R.test]
  refine (both_iff R _ _ _).trans (and_congr (tests R _ _ p (constant R a _))
    ((R.comp_eval (R.pair_eval s t)).trans ((verify_iff R _ _ _).trans ?_)))
  apply forall_congr'
  intro j
  rw [R.s,R.M.lt_next_iff,both_iff,compared,R.comp_eval (R.pair_eval
    (R.right_eval i j) (R.left_eval i j)),compared]

theorem agreement {a : ℕ} {c : Code} {b d i j : N}
    (x : Descent.inside W (domain a c) (R.pair b i))
    (y : Descent.inside W (domain a c) (R.pair d j)) :
    W relation (R.pair b i) (R.pair d j) ↔ W (indexOf c) i j := by
  obtain ⟨rfl,u⟩ := (admitted R _ _ _ _).mp x
  obtain ⟨rfl,v⟩ := (admitted R _ _ _ _).mp y
  obtain ⟨z,h,k⟩ : matchesAt R a c i j := (le_total j i).elim
    (fun l => (u j l).1) (fun l => (v i l).2)
  rw [edge R,R.test,R.run_iff h,R.run_iff k,eq_self,true_and]
  rfl
end R5KSeedSource
