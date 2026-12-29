import R5NewClockRoot
import R5NewClockGates

/-! 原 checked 头的实际行表，在任意原始算术模型中逐行读取。
推导行号在工作域的数上归纳，过程中不要求证明票或语法码是标准数。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewClock.Proof
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation
open R5UpperKB.Machine R5TranslateVerified
open R5TranslateCombined.Eval (checked)
variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    {h i : M.N} {D : Basis M} [OrderedBasis D] {W : Scope D} (A : Frame W)
    {a g : Obj D}

theorem checks (u : Pass R checked h) : R5TranslateEnd.Strict R h ∧
    R5TranslateVerified.Tests R h ∧ R5TranslateLogic.Tests R h ∧
    R5TranslateSorts.Tests R h ∧ R5TranslateLow.Tests R h := by
  change Pass R R5TranslateCombined.program h at u
  obtain ⟨p,k⟩ := (pass_meet R _ _ h).mp u
  obtain ⟨v,w⟩ := (pass_meet R _ _ h).mp k
  obtain ⟨s,t⟩ := (R5TranslateLow.passes R h).mp w
  obtain ⟨_,l⟩ := (R5TranslateSorts.pass_head R h).mp v
  have r := (pass_more R _ _ h).mp p
  exact ⟨s,r.2.2.1,r.2.2.2,l,t⟩

theorem leaves (u : Pass R checked h) (v : i < R.S (top R h)) :
    let z := slot R h i
    Leaf R z ↔ R5TranslateLogic.Logic R z ∨ R5TranslateSorts.Six R (R.left z) ∨
      Number R z ∨ (R5TranslateSorts.Other R z ∧ R5TranslateLow.Modes R z) := by
  obtain ⟨_,p,q,l,t⟩ := checks R u
  have a := (l i v).symm.trans (t i v)
  dsimp only [Leaf]
  have b := p i v
  have c := l i v
  unfold R5TranslateVerified.Validate at b
  unfold R5TranslateSorts.Validate at c
  rw [b,q i v,c]
  tauto

def Valid (D : Basis M) [OrderedBasis D] (a g : Obj D) (p : M.N) :=
  ∀ y, mem y a → bit g (natObj D p) y

include A in
/-- 仅由实数上实际的计算图读出任意程序和判值图。 -/
theorem pull {f : Raw.Func} (q : Raw.PR f) (h : M.N) (u : W.has a) (v : W.has g) :
    Slice W (omegaObj D) (fun j => ∃ i, j = natObj D i ∧ Valid D a g (f R (R.pair h i))) := by
  obtain ⟨c,_,e⟩ := q
  let P := fun j => ∃ z, Here z ∧ A.rel Raw.fstIndex z (natObj D h) ∧
    A.rel Raw.sndIndex z j ∧ ∃ p, Here p ∧ A.rel (Raw.runIndex c) z p ∧
      ∀ y, mem y a → bit g p y
  have b : Plain W (OneArg D) P := by
    refine Plain.existsPart false (Mark.const A.nums.omega) ?_
    intro X τ π m z k
    have n := Scope.down A.nums.omega (nat_mem D h)
    refine (A.test _ k (Mark.const n)).and ((A.test _ k (m.pull (Mark.id W))).and ?_)
    refine Plain.existsPart false (Mark.const A.nums.omega) ?_
    intro Y υ σ r p t
    refine (A.test _ (r.pull k) t).and (Plain.forallPart false (Mark.const u) ?_)
    intro Z κ δ l y w
    exact bit_plain (Mark.const v) (l.pull t) w
  refine (b.fast.sep A.nums.omega).congr ?_
  intro i j
  obtain ⟨i,rfl⟩ := (numbers _).mp j
  constructor
  · rintro ⟨z,l,p,q,r,k,t,b⟩
    obtain ⟨z,rfl⟩ := (numbers _).mp l
    obtain ⟨y,rfl⟩ := (numbers _).mp k
    rw [A.values,R.fst_graph] at p
    rw [A.values,R.snd_graph] at q
    rw [A.values,R.graph] at t
    refine ⟨i,rfl,?_⟩
    rw [p,q,R.pair_unpair]
    have eq : y = f R z := R.functional _ _ _ _ t (e R z)
    subst y
    exact b
  rintro ⟨j,m,b⟩
  obtain rfl := nat_inj D m
  refine ⟨_,nat_mem D (R.pair h i),?_,?_,_,nat_mem D (f R (R.pair h i)),?_,b⟩
  · rw [A.values,R.fst_graph,R.left_pair]
  · rw [A.values,R.snd_graph,R.right_pair]
  rw [A.values,R.graph]
  exact e R _

include A in
theorem induct (u : W.has a) (v : W.has g) (h : M.N)
    (step : ∀ i, i < R.S (top R h) → (∀ p, Prior R h i p → Valid D a g p) →
      Valid D a g (stmt R h i)) :
    ∀ i, i < R.S (top R h) → Valid D a g (stmt R h i) := by
  have t := pull R A slotProg.pr.left h u v
  have k := nat_mem D (R.S (top R h))
  have b := Scope.down A.nums.omega k
  have r := (ordinal_ord _).1 _ k
  have p := t
  obtain ⟨y,l,e⟩ := p
  have q : Slice W (natObj D (R.S (top R h)))
      (fun j => ∃ i, j = natObj D i ∧ Valid D a g (stmt R h i)) := by
    obtain ⟨z,c,o⟩ := ((Mark.id W).mem (Mark.const l)).sep b
    refine ⟨z,c,fun j => (o j).trans (and_congr_right fun d => ?_)⟩
    exact (e _).trans (and_iff_right (r _ d))
  have m (i j : M.N) : mem (natObj D i) (natObj D j) ↔ i < j := by
    rw [nat_lt,R.less]
  have z := (well_mem b).induct b q
  intro i h'
  have w := z (by
    intro x n ih
    obtain ⟨j,rfl⟩ := (numbers _).mp (r _ n)
    refine ⟨j,rfl,step j ((m _ _).mp n) ?_⟩
    rintro _ ⟨k,l,rfl⟩
    obtain ⟨w,t,o⟩ := ih _ ((m _ _).mpr (l.trans ((m _ _).mp n))) ((m _ _).mpr l)
    obtain rfl := nat_inj D t
    exact o) _ ((m _ _).mpr h')
  obtain ⟨j,l,u⟩ := w
  obtain rfl := nat_inj D l
  exact u

abbrev Sat (D : Basis M) [OrderedBasis D] (g : Obj D) (p : M.N) (x : Obj D) :=
  bit g (natObj D p) x

def tag (b : Bool) := if b then 6 else 5

structure Reads (a g : Obj D) (update : Bool → M.N → Obj D → Obj D → Prop) : Prop where
  negation : ∀ p y, mem y a → (Sat D g (neg R p) y ↔ ¬Sat D g p y)
  conjunction : ∀ p q y, mem y a →
    (Sat D g (R.pair (num R 4) (R.pair p q)) y ↔ Sat D g p y ∧ Sat D g q y)
  quantifier : ∀ b x p y, mem y a → (Sat D g (ex R (tag b) x p) y ↔
    ∃ w, mem w a ∧ update b x y w ∧ Sat D g p w)
  unchanged : ∀ b x p y w, Syntax R x p → ¬Free R b x p → mem y a → mem w a →
    update b x y w → (Sat D g p y ↔ Sat D g p w)

variable {R} {U : Bool → M.N → Obj D → Obj D → Prop}

theorem Reads.implication (d : Reads R a g U) (p q : M.N) {y : Obj D} (m : mem y a) :
    Sat D g (imp R p q) y ↔ (Sat D g p y → Sat D g q y) := by
  rw [imp,d.negation _ _ m,d.conjunction _ _ _ m,d.negation _ _ m]
  tauto

theorem Reads.general (d : Reads R a g U) (b : Bool) (x p : M.N) (h : Valid D a g p) :
    Valid D a g (gen R (tag b) x p) := by
  intro y m
  apply (d.negation _ _ m).mpr
  intro k
  obtain ⟨w,l,_,v⟩ := (d.quantifier b _ _ _ m).mp k
  exact (d.negation _ _ l).mp v (h _ l)

theorem Reads.eliminate (d : Reads R a g U) (b : Bool) (x p q : M.N)
    (u : Syntax R x q) (v : ¬Free R b x q) (h : Valid D a g (imp R p q)) :
    Valid D a g (imp R (ex R (tag b) x p) q) := by
  intro y m
  apply (d.implication _ _ m).mpr
  intro k
  obtain ⟨w,l,a,r⟩ := (d.quantifier b _ _ _ m).mp k
  exact (d.unchanged b x q _ _ u v m l a).mpr ((d.implication p q l).mp (h _ l) r)

/-- 实际叶的余项。归纳、消去与前提查找不在该条件中。 -/
def Leaves (R : RawModel M.pred) (h : M.N) (a g : Obj D) :=
  ∀ i, i < R.S (top R h) →
    let z := slot R h i
    (R5TranslateLogic.Logic R z ∨ R5TranslateSorts.Six R (R.left z) ∨
      Number R z ∨ (R5TranslateSorts.Other R z ∧ R5TranslateLow.Modes R z)) →
    Valid D a g (R.left z)

include A in
theorem derive (u : W.has a) (v : W.has g) (d : Reads R a g U)
    (w : Pass R checked h) (l : Leaves R h a g) :
    Valid D a g (lastProg.val R (R.right h)) := by
  have e := (checks R w).1.1
  rw [← e.last R]
  refine induct R A u v h ?_ _ (by rw [R.s]; exact R.M.lt_next _)
  intro i b t
  obtain ⟨_,_,q,k⟩ := e.step R b
  unfold stmt
  rcases k with k|⟨k,r⟩|⟨k,r|r⟩|⟨k,⟨p,r⟩|⟨p,r⟩⟩
  · exact l _ b ((leaves R w b).mp k)
  · exact fun y m => (d.implication _ _ m).mp (t _ r y m) (t _ k y m)
  · rw [r]
    exact d.general false _ _ (t _ k)
  · rw [r]
    exact d.general true _ _ (t _ k)
  · rw [r]
    exact d.eliminate false _ _ _ q p (t _ k)
  rw [r]
  exact d.eliminate true _ _ _ q p (t _ k)

end R5NewClock.Proof
