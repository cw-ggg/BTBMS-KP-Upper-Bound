import R5NewClockEnv

/-! 命题叶的内部布尔赋值。两次归纳均在工作域内对有界可分离的谓词进行。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewClock.Proof
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation
open R5TranslateLogic (Bit Value bitT valueT Table)
variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    {D : Basis M} [OrderedBasis D] {W : Scope D} (A : Frame W)
    {B F : Bool → Obj D} {g y : Obj D} {atom : Obj D → Obj D → Prop} {x p : M.N}

namespace PropTable

include R in
theorem before (i j : M.N) : mem (natObj D i) (natObj D j) ↔ i < j := by
  rw [nat_lt,R.less]

include R A in
theorem bounded (c : M.N) {P : Obj D → Prop} (d : Plain W (OneArg D) P)
    {Q : M.N → Prop} (e : ∀ i, P (natObj D i) ↔ Q i)
    (step : ∀ i, i < c → (∀ j, j < i → Q j) → Q i) : ∀ i, i < c → Q i := by
  have h := Scope.down A.nums.omega (nat_mem D c)
  have r := (ordinal_ord _).1 _ (nat_mem D c)
  have t := (well_mem h).induct h (d.fast.sep h)
  intro i hi
  refine (e i).mp (t ?_ _ ((before R _ _).mpr hi))
  intro z m ih
  obtain ⟨k,rfl⟩ := (numbers _).mp (r _ m)
  have u := (before R _ _).mp m
  refine (e k).mpr (step k u ?_)
  intro j l
  exact (e j).mp (ih _ ((before R _ _).mpr (l.trans u)) ((before R _ _).mpr l))

include A in
/-- 串长与界均可为非标准数。每个真值位直接由同一赋值下的真表决定。 -/
theorem realize (wg : W.has g) (wy : W.has y) (tab : Table R p) :
    ∃ l, l < R5TranslateLogic.bound R p ∧ ∀ i, i < R.S p → (Bit R l i ↔ Sat D g i y) := by
  let b := R5TranslateLogic.bound R p
  let P := fun k => ∃ l, mem l (natObj D b) ∧
    ∀ i, mem i k → (A.rel (indexOf bitT.code) l i ↔ bit g i y)
  let Q := fun k => ∃ l, l < b ∧ ∀ i, i < k → (Bit R l i ↔ Sat D g i y)
  have d : Plain W (OneArg D) P := by
    refine Plain.existsPart false (Mark.const (Scope.down A.nums.omega (nat_mem D b))) ?_
    intro X τ π m l h
    refine Plain.forallPart false (m.pull (Mark.id W)) ?_
    intro Y υ σ n i w
    exact (A.test _ (n.pull h) w).iff (bit_plain (Mark.const wg) w (Mark.const wy))
  have e (k) : P (natObj D k) ↔ Q k := by
    have read (l i) : A.rel (indexOf bitT.code) (natObj D l) (natObj D i) ↔ Bit R l i := by
      rw [A.values,R.test]; rfl
    constructor
    · rintro ⟨l,u,h⟩
      obtain ⟨l,rfl⟩ := (numbers _).mp ((ordinal_ord _).1 _ (nat_mem D b) _ u)
      exact ⟨l,(before R _ _).mp u,fun i m => (read l i).symm.trans (h _ ((before R _ _).mpr m))⟩
    rintro ⟨l,u,h⟩
    refine ⟨_,(before R (D:=D) _ _).mpr u,?_⟩
    intro i m
    obtain ⟨i,rfl⟩ := (numbers _).mp ((ordinal_ord _).1 _ (nat_mem D k) _ m)
    exact (read l i).trans (h i ((before R _ _).mp m))
  refine bounded R A (R.S (R.S p)) d e ?_ _ (by rw [R.s]; exact R.M.lt_next _)
  intro k u ih
  rcases R.cases_num k with z|⟨i,z⟩
  · rw [z]; exact ⟨_,tab.2.1,fun j m => ((R.M.zero j).not_gt (R.z ▸ m)).elim⟩
  have t : i < k := by rw [z,R.s]; exact R.M.lt_next _
  have le : k ≤ R.S p := R.M.lt_next_iff.mp (by rw [← R.s]; exact u)
  have v := t.trans_le le
  obtain ⟨l,m,h⟩ := ih _ t
  obtain ⟨a,j,w,r,a',j',w',r'⟩ := ((tab.2.2 l m).2 i v).1
  have nextWord {s} (f : s < b) (q : Bit R s i ↔ Sat D g i y)
      (c : ∀ j, j < i → (Bit R s j ↔ Bit R l j)) : Q k := by
    refine ⟨s,f,fun j n => ?_⟩
    rw [z,R.s] at n
    rcases R.M.cleave n with l|rfl
    · exact (c _ l).trans (h _ l)
    exact q
  by_cases a : Sat D g i y
  · exact nextWord j (iff_of_true w a) r
  exact nextWord j' (iff_of_false w' a) r'

/-- 否定、合取使用严格更小的受检子式。其余五种标签直接读串。 -/
theorem comparison {a : Obj D} {U : Update D} {l i : M.N}
    (eqn : Equations R a g atom U) (m : mem y a) (shape : Inspect R x i)
    (t : R5TranslateLogic.Equation R l i) (f : Bit R l i ↔ Sat D g i y)
    (ih : ∀ j, j < i → IsCode R j → (Value R l j ↔ Sat D g j y)) :
    Value R l i ↔ Sat D g i y := by
  have leaf {n} (hn : R.left i = num R n) (u : n ≠ 3) (v : n ≠ 4) :
      Value R l i ↔ Sat D g i y := by
    have inj : Function.Injective (num R) := by
      apply StrictMono.injective
      apply strictMono_nat_of_lt_succ
      intro j
      rw [R5UpperTranslation.num,R.s]
      exact R.M.lt_next _
    exact (t.2.2 (fun e => u (inj (hn.symm.trans e)))
      (fun e => v (inj (hn.symm.trans e)))).trans f
  rcases shape with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,u,_⟩|⟨h,u,v,_⟩|⟨h,_⟩|⟨h,_⟩
  · exact leaf h (by decide) (by decide)
  · exact leaf h (by decide) (by decide)
  · exact leaf h (by decide) (by decide)
  · have e := eqn.negation (R.right i) y m
    rw [neg,← h,R.pair_unpair] at e
    exact (t.1 h).trans ((not_congr (ih _ u.1 u.2)).trans e.symm)
  · have e := eqn.conjunction (R.left (R.right i)) (R.right (R.right i)) y m
    rw [R.pair_unpair,← h,R.pair_unpair] at e
    exact (t.2.1 h).trans ((and_congr (ih _ u.1 u.2) (ih _ v.1 v.2)).trans e.symm)
  · exact leaf h (by decide) (by decide)
  exact leaf h (by decide) (by decide)

end PropTable

include A in
/-- 命题检验通过的内部公式在赋值域中全称有效。 -/
theorem table (P : Pool W B F) (wg : W.has g)
    (eqn : Equations R (Pool.domain F) g atom (Pool.change B F))
    (syn : Syntax R x p) (tab : R5TranslateLogic.Table R p) :
    Valid D (Pool.domain F) g p := by
  intro y m
  have wy := Scope.down P.has m
  obtain ⟨l,u,f⟩ := PropTable.realize R A wg wy tab
  let T := fun i => A.rel (Raw.runIndex canon.code) i (natObj D R.one) →
    (A.rel (indexOf valueT.code) (natObj D l) i ↔ bit g i y)
  have d : Plain W (OneArg D) T := by
    have k := Mark.id W
    exact (A.test _ k (Mark.const (Scope.down A.nums.omega (nat_mem D R.one)))).imp
      ((A.test _ (Mark.const (Scope.down A.nums.omega (nat_mem D l))) k).iff
        (bit_plain (Mark.const wg) k (Mark.const wy)))
  have e (i) : T (natObj D i) ↔ (IsCode R i → (Value R l i ↔ Sat D g i y)) := by
    unfold T
    rw [A.values,R.graph,A.values,R.test]; rfl
  have v := PropTable.bounded R A (R.S p) d e (fun i h ih c =>
    PropTable.comparison R eqn m (syn.2 _ h c) (((tab.2.2 l u).2 _ h).2 c) (f _ h) ih)
  exact (v p (by rw [R.s]; exact R.M.lt_next _) syn.1).mp (tab.2.2 l u).1

end R5NewClock.Proof
