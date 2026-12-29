import R5NewClockTags

/-! 内部关系号与原受检头中的燃料测试。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewAtoms
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation
open R5NewClock R5NewClock.Proof
open R5TranslateEnd (mark)
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    (A : Frame W) {X : Type} {τ : Input D X}

def someNumber (Q : Obj D → Prop) := ∃ i, Q (natObj D i)

include A in
theorem some_plain {Q : X → Obj D → Prop}
    (q : ∀ {Y : Type} {υ : Input D Y} {π : Y → X}, Subst W υ τ π →
      ∀ {i}, Mark W υ i → Plain W υ (fun y => Q (π y) (i y))) :
    Plain W τ (fun x => someNumber (Q x)) := by
  have d : Plain W τ (fun x => ∃ z, mem z (omegaObj D) ∧ Q x z) :=
    Plain.existsPart false (Mark.const A.nums.omega) (fun _ p _ k => q p k)
  apply d.congr
  intro x
  constructor
  · rintro ⟨z,h,k⟩
    obtain ⟨i,rfl⟩ := (numbers _).mp h
    exact ⟨_,k⟩
  exact fun ⟨i,h⟩ => ⟨_,nat_mem D i,h⟩

def advance : ℕ → Obj D → Obj D → Prop :=
  Nat.rec (motive := fun _ => Obj D → Obj D → Prop) (fun i k => k = i)
    (fun _ prev i k => someNumber fun j => A.rel Raw.succIndex i j ∧ prev j k)

theorem advance_zero (i k : Obj D) : advance A 0 i k ↔ k = i := Iff.rfl

theorem advance_succ (n : ℕ) (i k : Obj D) : advance A (n+1) i k ↔
    someNumber fun j => A.rel Raw.succIndex i j ∧ advance A n j k := Iff.rfl

theorem advance_plain (n : ℕ) : LocalRelation W (advance A n) := by
  induction n with
  | zero => exact fun _ _ _ _ p q => Plain.eq q p
  | succ n ih =>
    intro X τ i k p q
    simp only [advance_succ]
    refine some_plain A ?_
    intro Y υ π m j r
    exact (A.test _ (m.pull p) r).and (ih r (m.pull q))

def packed (z x y : Obj D) := A.rel Raw.fstIndex z x ∧ A.rel Raw.sndIndex z y

theorem packed_plain : LocalRow W (packed A) :=
  fun _ _ _ _ _ p q r => (A.test _ p q).and (A.test _ p r)

def fuel (e x y : Obj D) := someNumber fun u => packed A u x y ∧
  someNumber fun v => packed A v e u ∧
    someNumber fun b => A.rel (indexOf R5TranslateEval.P.fuel.code) v b

theorem fuel_plain : LocalRow W (fuel A) := by
  intro X τ e x y p q r
  refine some_plain A ?_
  intro Y υ π m u s
  refine (packed_plain A s (m.pull q) (m.pull r)).and (some_plain A ?_)
  intro Z κ σ n v t
  refine (packed_plain A t ((m.trans n).pull p) (n.pull s)).and (some_plain A ?_)
  intro T η γ l b h
  exact A.test _ (l.pull t) h

variable [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)

include R in
theorem advance_five (i k : M.N) : advance A 5 (natObj D i) (natObj D k) ↔ k = mark R i := by
  simp only [advance_succ,advance_zero,someNumber,A.values,R.succ_graph,exists_eq_left,(nat_inj D).eq_iff,mark]

include R in
theorem packed_iff (z x y : M.N) : packed A (natObj D z) (natObj D x) (natObj D y) ↔
    z = R.pair x y := by
  rw [packed,A.values,A.values,R.fst_graph,R.snd_graph]
  constructor
  · rintro ⟨rfl,rfl⟩
    exact (R.pair_unpair z).symm
  rintro rfl
  exact ⟨(R.left_pair x y).symm,(R.right_pair x y).symm⟩

theorem fuel_iff (e x y : M.N) : fuel A (natObj D e) (natObj D x) (natObj D y) ↔
    ∃ b, R5UpperKB.Machine.Yes R R5TranslateEval.P e x y b := by
  simp only [fuel,someNumber,packed_iff A R,exists_eq_left,A.values,R5UpperKB.Machine.Yes]

theorem mark_inj : Function.Injective (mark R) := by
  intro i j e
  simp only [mark,R.succ_injective.eq_iff] at e
  exact e

theorem mark_ne (k : M.N) {n : ℕ} (h : n < 5) : mark R k ≠ num R n := by
  have a (x : M.N) : R.S x ≠ R.zero := by
    rw [R.s,R.z]
    exact ne_of_gt ((R.M.zero x).trans_lt (R.M.lt_next _))
  rcases (show n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
    simp only [mark,R5UpperTranslation.num,R.succ_injective.eq_iff,ne_eq,a,not_false_eq_true]

end R5NewAtoms
