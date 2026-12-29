import R5NewAtomsBase

/-! 三个分类守卫、两种隶属与任意内部关系号在同一带标签个体域上的解释。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewAtoms
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation
open R5NewClock R5NewClock.Proof
open R5TranslateEnd (mark)
variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    {D : Basis M} [OrderedBasis D] {W : Scope D} (A : Frame W) {t : Obj D}

def belongs (n : ℕ) (a b x y : Obj D) :=
  ∃ i, mem i a ∧ x = tagged R n i ∧ ∃ j, mem j b ∧ y = tagged R (n+1) j ∧ mem i j

include A in
theorem belongs_plain (n : ℕ) {a b : Obj D} (u : W.has a) (v : W.has b) :
    LocalRelation W (belongs R n a b) := by
  intro T τ x y p q
  refine Plain.existsPart false (Mark.const u) ?_
  intro U υ π m i k
  refine (tag_plain R A n k (m.pull p)).and (Plain.existsPart false (Mark.const v) ?_)
  intro Z κ σ l j h
  exact (tag_plain R A _ h ((m.trans l).pull q)).and (Plain.mem (l.pull k) h)

theorem belongs_iff (n : ℕ) {a b i j : Obj D} (u : mem i a) (v : mem j b) :
    belongs R n a b (tagged R n i) (tagged R (n+1) j) ↔ mem i j := by
  refine ⟨?_,fun h => ⟨_,u,rfl,_,v,rfl,h⟩⟩
  rintro ⟨x,_,p,y,_,q,h⟩
  obtain rfl := tag_inj R n p
  obtain rfl := tag_inj R (n+1) q
  exact h

def running (p x y : Obj D) := someNumber fun k => advance A 5 k p ∧
  someNumber fun i => x = tagged R 0 i ∧
    someNumber fun j => y = tagged R 0 j ∧ fuel A k i j

theorem running_plain : LocalRow W (running R A) := by
  intro T τ p x y d e f
  refine some_plain A ?_
  intro U υ π m k a
  refine (advance_plain A 5 a (m.pull d)).and (some_plain A ?_)
  intro Z κ σ n i b
  refine (tag_plain R A 0 b ((m.trans n).pull e)).and (some_plain A ?_)
  intro H η γ l j c
  exact (tag_plain R A 0 c (((m.trans n).trans l).pull f)).and
    (fuel_plain A ((n.trans l).pull a) (l.pull b) c)

theorem running_iff (k i j : M.N) :
    running R A (natObj D (mark R k)) (N R D i) (N R D j) ↔
      ∃ b, R5UpperKB.Machine.Yes R R5TranslateEval.P k i j b := by
  simp only [running,someNumber,advance_five A R,(mark_inj R).eq_iff,N,
    (tag_inj R 0).eq_iff,(nat_inj D).eq_iff,exists_eq_left',fuel_iff A R]

theorem no_run (x y : Obj D) {n : ℕ} (h : n < 5) : ¬running R A (natObj D (num R n)) x y := by
  rintro ⟨k,a,_⟩
  exact mark_ne R k h ((advance_five A R k _).mp a).symm

def V (t p x y : Obj D) :=
  (p = label R D 0 ∧ x = y ∧ mem x (block R 0 (omegaObj D))) ∨
  (p = label R D 1 ∧ x = y ∧ mem x (block R 1 A.set)) ∨
  (p = label R D 2 ∧ x = y ∧ mem x (block R 2 (families A t))) ∨
  (p = label R D 3 ∧ belongs R 0 (omegaObj D) A.set x y) ∨
  (p = label R D 4 ∧ belongs R 1 A.set (families A t) x y) ∨
  running R A p x y

theorem plain (w : W.has t) : LocalRow W (V R A t) := by
  intro T τ p x y d e f
  have l (n) := Plain.eq d (Mark.const (label_has R A n))
  have g (n) {a : Obj D} (u : W.has a) := (l n).and ((Plain.eq e f).and
    (Plain.mem e (Mark.const (block_has R A n u))))
  have u := (families_spec A w).1
  exact (g 0 A.nums.omega).or ((g 1 A.power.1).or ((g 2 u).or
    (((l 3).and (belongs_plain R A 0 A.nums.omega A.power.1 e f)).or
    (((l 4).and (belongs_plain R A 1 A.power.1 u e f)).or (running_plain R A d e f)))))

theorem label_eq {i j : ℕ} : natObj D (num R i) = label R D j ↔ i = j := numeral_eq R

theorem mark_label (k : M.N) {n : ℕ} (h : n < 5) : natObj D (mark R k) ≠ label R D n :=
  fun e => mark_ne R k h (nat_inj D e)

theorem run (k i j : M.N) : V R A t (natObj D (mark R k)) (N R D i) (N R D j) ↔
    ∃ b, R5UpperKB.Machine.Yes R R5TranslateEval.P k i j b := by
  simp (disch:=decide) [V,mark_label R,running_iff R A]

theorem gateN (z : Obj D) : V R A t (natObj D (num R 0)) z z ↔ ∃ i, z = N R D i := by
  simp [V,label_eq R,no_run R A z z (n:=0) (by decide),blockN]

theorem gateX (z : Obj D) : V R A t (natObj D (num R 1)) z z ↔ ∃ x, z = X R A x := by
  simp [V,label_eq R,no_run R A z z (n:=1) (by decide),blockX]

theorem gateY (w : W.has t) (z : Obj D) : V R A t (natObj D (num R 2)) z z ↔
    ∃ f, A.region t f ∧ z = Y R A f := by
  simp [V,label_eq R,no_run R A z z (n:=2) (by decide),blockY R A w]

theorem member (i : M.N) (x : A.view.R) : V R A t (natObj D (num R 3)) (N R D i) (X R A x) ↔
    mem (natObj D i) x.val := by
  simp [V,label_eq R,no_run R A _ _ (n:=3) (by decide)]
  exact belongs_iff R 0 (nat_mem D i) x.property

theorem upper (w : W.has t) (x : A.view.R) (f : A.view.F) (h : A.region t f) :
    V R A t (natObj D (num R 4)) (X R A x) (Y R A f) ↔ mem x.val f.val := by
  simp [V,label_eq R,no_run R A _ _ (n:=4) (by decide)]
  exact belongs_iff R 1 x.property (((families_spec A w).2 _).mpr ⟨h,f.property.2⟩)

def tags (w : W.has t) {B : Bool → Obj D} (e : B false = base R A t) :
    Tags R A B (V R A t) t where
  N := N R D
  X := X R A
  Y := Y R A
  inj := inj R
  injX := injX R A
  injY := injY R A
  num_in i := by rw [e,mem_base R A w]; exact .inl ⟨i,rfl⟩
  real x := by rw [e,mem_base R A w]; exact .inr (.inl ⟨x,rfl⟩)
  family f h := by rw [e,mem_base R A w]; exact .inr (.inr ⟨f,h,rfl⟩)
  localN := localN R A
  localX := localX R A
  localY := localY R A w
  gateN z _ := gateN R A z
  gateX z _ := gateX R A z
  gateY z _ := gateY R A w z
  member := member R A
  upper := upper R A w
  run := run R A

theorem interpret (w : W.has t) : Interpreted R A t :=
  ⟨base R A t,V R A t,has R A w,plain R A w,⟨tags R A w rfl⟩⟩

theorem interpreted {K : Space D} (_s : Prepared W 1 K) (w : W.has t) :
    Interpreted R A t := interpret R A w

end R5NewAtoms
