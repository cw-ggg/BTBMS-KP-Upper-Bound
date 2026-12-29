import R5NewClockProof

/-! 逐项读取实际受检语法中的数对码。
合法构造子的比较使用同一原始模型中的真算术。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewClock.Proof
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation
variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    {D : Basis M} [OrderedBasis D] {W : Scope D} (A : Frame W)
    {a g : Obj D} {X : Type} {τ : Input D X} {f : X → Obj D}

def unpack (p : Obj D) (Q : Obj D → Obj D → Prop) :=
  ∃ i, Here i ∧ A.rel Raw.fstIndex p i ∧ ∃ j, Here j ∧ A.rel Raw.sndIndex p j ∧ Q i j

omit [LinearOrder M.N] [Zero M.N] in
theorem unpack_plain {Q : X → Obj D → Obj D → Prop} (d : Mark W τ f)
    (q : ∀ {Y : Type} {υ : Input D Y} {π : Y → X}, Subst W υ τ π →
      ∀ {i j}, Mark W υ i → Mark W υ j → Plain W υ (fun y => Q (π y) (i y) (j y))) :
    Plain W τ (fun x => unpack A (f x) (Q x)) := by
  refine Plain.existsPart false (Mark.const A.nums.omega) ?_
  intro Y υ π m i l
  refine (A.test _ (m.pull d) l).and (Plain.existsPart false (Mark.const A.nums.omega) ?_)
  intro Z κ σ n j h
  exact (A.test _ ((m.trans n).pull d) h).and (q (m.trans n) (n.pull l) h)

theorem unpack_pair (i j : M.N) (Q : Obj D → Obj D → Prop) :
    unpack A (natObj D (R.pair i j)) Q ↔ Q (natObj D i) (natObj D j) := by
  constructor
  · rintro ⟨x,m,l,y,n,k,q⟩
    obtain ⟨x,rfl⟩ := (numbers _).mp m
    obtain ⟨y,rfl⟩ := (numbers _).mp n
    rw [A.values,R.fst_graph,R.left_pair] at l
    rw [A.values,R.snd_graph,R.right_pair] at k
    exact l ▸ k ▸ q
  intro q
  refine ⟨_,nat_mem D i,?_,_,nat_mem D j,?_,q⟩
  · rw [A.values,R.fst_graph,R.left_pair]
  rw [A.values,R.snd_graph,R.right_pair]

omit [LinearOrder M.N] [Zero M.N] in
theorem unpack_congr {p : Obj D} {Q T : Obj D → Obj D → Prop}
    (h : ∀ i j, Q i j ↔ T i j) : unpack A p Q ↔ unpack A p T := by
  rw [show Q=T from funext fun i => funext fun j => propext (h i j)]

theorem taller (t : History.TrueArithmetic M) (n : ℕ) (l : 0 < n) (x : M.N) :
    x < R.pair (num R n) x := by
  have h := Raw.PR.id.lt ((pr_num n).pair Raw.PR.id)
  refine R5UpperSeeds.transfer (facts t) R h ?_ x
  intro i
  rw [num_std]
  exact lt_of_le_of_lt (Nat.right_le_pair 0 i) (Nat.pair_lt_pair_left i l)

theorem digits (t : History.TrueArithmetic M) {i j : ℕ} :
    natObj D (num R i) = natObj D (num R j) ↔ i=j := by
  refine ⟨fun m => ?_,fun p => p ▸ rfl⟩
  by_contra e
  exact R5UpperSeeds.transfer (facts t) R ((pr_num i).eq (pr_num j)).neg
    (fun x => by rw [num_std,num_std]; exact e) R.zero (nat_inj D m)

def EarlierBit (g i j y : Obj D) := mem j i ∧ bit g j y

omit [LinearOrder M.N] [Zero M.N] in
theorem before_bit {i j g h : Obj D} (m : Here i) (r : Align (omegaObj D) mem i g h)
    (y : Obj D) : EarlierBit g i j y ↔ EarlierBit h i j y := by
  refine and_congr_right fun b => ?_
  have t := r j ((ordinal_ord _).1 _ m _ b) b
  constructor
  · rintro ⟨z,_,p,v⟩
    have q := (t _).mp p
    exact ⟨z,q.bounds.2,q,v⟩
  rintro ⟨z,_,p,v⟩
  have q := (t _).mpr p
  exact ⟨z,q.bounds.2,q,v⟩

include R in
theorem earlier_iff {p q : M.N} (l : p < q) (y : Obj D) :
    EarlierBit g (natObj D q) (natObj D p) y ↔ Sat D g p y := by
  exact and_iff_right ((nat_lt D p q).mpr (by rw [R.less]; exact l))

abbrev Update (D : Basis M) := Bool → Obj D → Obj D → Obj D → Prop

def node (a : Obj D) (atom : X → Obj D → Obj D → Prop) (U : Update D)
    (x : X) (g i y : Obj D) :=
  unpack A i fun j r =>
    ((j = natObj D (num R 0) ∨ j = natObj D (num R 1) ∨ j = natObj D (num R 2)) ∧ atom x i y) ∨
    (j = natObj D (num R 3) ∧ ¬EarlierBit g i r y) ∨
    (j = natObj D (num R 4) ∧ unpack A r (fun p q => EarlierBit g i p y ∧ EarlierBit g i q y)) ∨
    (j = natObj D (num R 5) ∧ unpack A r (fun v p =>
      ∃ w, mem w a ∧ U false v y w ∧ EarlierBit g i p w)) ∨
    (j = natObj D (num R 6) ∧ unpack A r (fun v p =>
      ∃ w, mem w a ∧ U true v y w ∧ EarlierBit g i p w))

omit [LinearOrder M.N] [Zero M.N] in
theorem earlier_plain {i j g y : X → Obj D} (p : Mark W τ g) (q : Mark W τ i)
    (r : Mark W τ j) (d : Mark W τ y) :
    Plain W τ (fun x => EarlierBit (g x) (i x) (j x) (y x)) :=
  (Plain.mem r q).and (bit_plain p r d)

variable {U : Update D} {atom : X → Obj D → Obj D → Prop}

def Atomic (W : Scope D) (τ : Input D X) (atom : X → Obj D → Obj D → Prop) :=
  ∀ ⦃Y : Type⦄ ⦃υ : Input D Y⦄ ⦃π : Y → X⦄, Subst W υ τ π →
    ∀ ⦃f g⦄, Mark W υ f → Mark W υ g → Plain W υ (fun y => atom (π y) (f y) (g y))

theorem node_rule (l : W.has a) (d : Atomic W τ atom) (u : ∀ b, LocalRow W (U b)) :
    Truth.Rule W τ (node R A a atom U) := by
  constructor
  · intro Y υ π m g i y p q r
    refine unpack_plain A q ?_
    intro Z κ σ n j k v w
    have tag (z : ℕ) := Plain.eq v (Mark.const (Scope.down A.nums.omega (nat_mem D (num R z))))
    let e := n.pull p
    let f := n.pull q
    let h := n.pull r
    refine (((tag 0).or ((tag 1).or (tag 2))).and (d (m.trans n) f h)).or
      (((tag 3).and (earlier_plain e f w h).neg).or
      (((tag 4).and (unpack_plain A w ?_)).or
      (((tag 5).and (unpack_plain A w ?_)).or ((tag 6).and (unpack_plain A w ?_)))))
    · intro L ξ δ o s t x z
      exact (earlier_plain (o.pull e) (o.pull f) x (o.pull h)).and
        (earlier_plain (o.pull e) (o.pull f) z (o.pull h))
    all_goals
      intro L ξ δ o s t x z
      refine Plain.existsPart false (Mark.const l) ?_
      intro T η γ b v c
      let j := o.trans b
      exact (u _ (b.pull x) (j.pull h) c).and (earlier_plain (j.pull e) (j.pull f) (b.pull z) c)
  intro x i g h m e
  funext y
  apply propext
  refine unpack_congr A fun j r => or_congr Iff.rfl
    (or_congr (and_congr Iff.rfl (not_congr (before_bit m e y)))
      (or_congr (and_congr Iff.rfl (unpack_congr A fun p q =>
        and_congr (before_bit m e y) (before_bit m e y))) (or_congr ?_ ?_)))
  all_goals exact and_congr Iff.rfl (unpack_congr A fun v p => exists_congr fun w =>
    and_congr Iff.rfl (and_congr Iff.rfl (before_bit m e w)))

end R5NewClock.Proof
