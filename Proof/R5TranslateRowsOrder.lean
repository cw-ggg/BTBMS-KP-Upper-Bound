import R5UpperTranslation

/-! 内部行序、元数预算及分块地址。仅对模型接纳的算术谓词归纳。 -/
set_option autoImplicit false
namespace R5TranslateRows
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Geo R5UpperTranslation
open Raw (PR PRPred Func)
noncomputable section
variable {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop} (R : RawModel W)

abbrev add := (PA.numbers R.toRaw).plus
abbrev mul := (PA.numbers R.toRaw).times

theorem pr_add {f g : Func} (u : PR f) (v : PR g) :
    PR (fun r z => add r (f r z) (g r z)) := by
  obtain ⟨c,h,e⟩ := u.pair v
  exact ⟨.comp PA.add c,⟨PA.add_pr,h⟩,fun r x => (r.comp_eval (e r x)).mpr
    ((PA.numbers r.toRaw).add_eval _ _)⟩

theorem pr_mul {f g : Func} (u : PR f) (v : PR g) :
    PR (fun r z => mul r (f r z) (g r z)) := by
  obtain ⟨c,h,e⟩ := u.pair v
  exact ⟨.comp PA.mul c,⟨PA.mul_pr,h⟩,fun r x => (r.comp_eval (e r x)).mpr
    ((PA.numbers r.toRaw).mul_eval _ _)⟩

theorem fn_arith (f : α → α → α) (c : Nat.Partrec.Code)
    (run : ∀ x y, R.run c (R.pair x y) (f x y)) (x : α) : Fn R.M (f x) := by
  apply R.M.graph
  intro g t hg ht
  have v := R.run_def c ((R.M.K x).pair hg) ht
  refine v.of_eq (fun i => ?_)
  rw [← R.p]
  exact ⟨R.functional _ _ _ _ (run _ _),fun e => e ▸ run _ _⟩

theorem fn_add (x : α) : Fn R.M (add R x) :=
  fn_arith R _ _ (PA.numbers R.toRaw).add_eval x

theorem iterate_mono {f : α → α} (a : Fn R.M f) (s : ∀ y, f y ≤ f (R.S y)) :
    Monotone f := by
  intro i j e
  refine R.M.ind (((R.M.K i).le R.M.idFn).imp ((R.M.K (f i)).le a)) ?_ ?_ j e
  · intro l
    rw [le_antisymm l (R.M.zero _)]
  intro k ih l
  rcases lt_or_eq_of_le l with lt|eq
  · exact (ih (R.M.lt_next_iff.mp lt)).trans (R.s ▸ s k)
  rw [eq]

theorem plus_step (x y : α) : add R x (R.S y) = R.S (add R x y) :=
  (PA.numbers R.toRaw).add_step x y

theorem plus_zero (x : α) : add R x R.zero = x := (PA.numbers R.toRaw).add_zero x

theorem times_step (x y : α) : mul R x (R.S y) = add R (mul R x y) x :=
  (PA.numbers R.toRaw).mul_step x y

theorem plus_mono (x : α) : Monotone (add R x) :=
  iterate_mono R (fn_add R x) (by intro i; rw [plus_step,R.s]; exact (R.M.lt_next _).le)

theorem plus_lt (x : α) : StrictMono (add R x) := by
  intro i j h
  have e : R.S i ≤ j := by rw [R.s]; exact (R.M.next _ _).mpr h
  have a := plus_mono R x e
  rw [plus_step,R.s] at a
  exact (R.M.next _ _).mp a

theorem lower (x y : α) : x ≤ add R x y := by
  have e : R.zero ≤ y := R.z.symm ▸ R.M.zero y
  exact (plus_zero R x).symm.le.trans (plus_mono R x e)

theorem times_mono (x : α) : Monotone (mul R x) :=
  iterate_mono R (fn_arith R _ _ (PA.numbers R.toRaw).mul_eval x)
    (by intro i; rw [times_step]; exact lower R _ _)

theorem step_plus (x y : α) : add R (R.S x) y = R.S (add R x y) := by
  have t : Fn R.M (fun z => R.S (add R x z)) := by rw [R.s]; exact (fn_add R x).succ
  refine R.M.ind ((fn_add R (R.S x)).eq t) ?_ ?_ y
  · rw [← R.z,plus_zero,plus_zero]
  intro i ih
  rw [← R.s,plus_step,plus_step,ih]

theorem num_lt : StrictMono (num R) := by
  apply strictMono_nat_of_lt_succ
  intro a
  rw [num,R.s]; exact R.M.lt_next _

def index (i a : α) := add R (mul R (num R 3) i) a

def rank (i : α) (a : ℕ) := index R i (num R a)

def addr (C r n : α) := add R (mul R (R.S C) r) n

def budget (C r n : α) := add R n r ≤ C

theorem block {w i j n m : α} (a : n < w) (l : i < j) :
    add R (mul R w i) n < add R (mul R w j) m := by
  have e : R.S i ≤ j := by rw [R.s]; exact (R.M.next _ _).mpr l
  have s := times_mono R w e
  rw [times_step] at s
  exact (plus_lt R _ a).trans_le (s.trans (lower R _ _))

theorem phase {h i p : α} {a : ℕ} (o : Occurs R h i a p) : a < 3 := by
  rcases o.2 with ⟨rfl,_⟩|⟨_,_,_,⟨rfl,_⟩|⟨rfl,_⟩⟩ <;> decide

theorem earlier_rank {h i j p : α} {a b : ℕ} (o : Occurs R h j b p)
    (l : j < i ∨ j = i ∧ b < a) : rank R j b < rank R i a := by
  rcases l with u|⟨rfl,u⟩
  · exact block R (num_lt R (phase R o)) u
  exact plus_lt R _ (num_lt R u)

theorem copy {C n r s : α} (b : budget R C r n) (l : s < r) :
    budget R C s n ∧ budget R C s (R.S n) := by
  refine ⟨(plus_mono R _ l.le).trans b,?_⟩
  unfold budget
  rw [step_plus,← plus_step]
  exact (plus_mono R _ (by rw [R.s]; exact (R.M.next _ _).mpr l)).trans b

theorem addr_lt {C n r s : α} (b : budget R C r n) (l : r < s) (m : α) :
    addr R C r n < addr R C s m := by
  apply block R _ l
  rw [R.s]; exact R.M.lt_next_iff.mpr ((lower R _ _).trans b)

theorem arity_unique {C r s n m : α} (b : budget R C r n) (d : budget R C s m)
    (e : addr R C r n = addr R C s m) : n = m := by
  rcases lt_trichotomy r s with h|rfl|h
  · exact ((addr_lt R b h m).ne e).elim
  · exact (plus_lt R _).injective e
  exact ((addr_lt R d h n).ne e.symm).elim

def limit (h C : α) := addr R C (rank R (R.S (top R h)) 0) R.zero

theorem addr_bound {h i p C n : α} {a : ℕ} (o : Occurs R h i a p)
    (b : budget R C (rank R i a) n) : addr R C (rank R i a) n < limit R h C :=
  addr_lt R b (earlier_rank R o (.inl o.1)) _

end
end R5TranslateRows
