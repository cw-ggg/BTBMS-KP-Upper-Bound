import R5NewClockRead

/-! 对任意内部语法码，未自由出现的变元不改变真值。
需要的赋值运算规律只有同槽覆盖、异槽交换和原子查值。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewClock.Proof
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation
variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    {D : Basis M} [OrderedBasis D] {W : Scope D} (A : Frame W)
    {a g : Obj D} {U : Update D} {atom : Obj D → Obj D → Prop}

def Independent (D : Basis M) [OrderedBasis D] (a g : Obj D) (U : Update D)
    (b : Bool) (x p : M.N) :=
  ∀ y, mem y a → ∀ w, mem w a → updates U b x y w → (Sat D g p y ↔ Sat D g p w)

include A in
theorem independent_slice (v : W.has a) (w : W.has g) (u : ∀ b, LocalRow W (U b))
    (b : Bool) (x : M.N) : Slice W (omegaObj D) (fun z => ∃ p, z=natObj D p ∧
      ((Syntax R x p ∧ ¬Free R b x p) → Independent D a g U b x p)) := by
  have q := (pr_syntax Raw.PR.id.left Raw.PR.id.right).and
    (pr_freeTest b Raw.PR.id.left Raw.PR.id.right).neg
  obtain ⟨c,_,t⟩ := q
  let O := omegaObj D
  let P := fun i => (∃ z, mem z O ∧ A.rel Raw.fstIndex z (natObj D x) ∧
    A.rel Raw.sndIndex z i ∧ A.rel (Raw.runIndex c) z (natObj D R.one)) →
    ∀ y, mem y a → ∀ r, mem r a → updates U b x y r → (bit g i y ↔ bit g i r)
  have k : Plain W (OneArg D) P := by
    have l := Mark.const (τ:=OneArg D) (Scope.down A.nums.omega (nat_mem D x))
    refine Plain.imp (Plain.existsPart false (Mark.const A.nums.omega) ?_)
      (Plain.forallPart false (Mark.const v) ?_)
    · intro Y υ π m z r
      exact (A.test _ r (m.pull l)).and ((A.test _ r (m.pull (Mark.id W))).and
        (A.test _ r (Mark.const (Scope.down A.nums.omega (nat_mem D R.one)))))
    intro Y υ π m y r
    refine Plain.forallPart false (Mark.const v) ?_
    intro Z κ σ n z h
    let e := m.trans n
    let i := e.pull (Mark.id W)
    exact (u b (e.pull l) (n.pull r) h).imp
      ((bit_plain (Mark.const w) i (n.pull r)).iff (bit_plain (Mark.const w) i h))
  refine (k.fast.sep A.nums.omega).congr ?_
  intro i m
  obtain ⟨p,rfl⟩ := (numbers _).mp m
  have l : (∃ z, mem z O ∧ A.rel Raw.fstIndex z (natObj D x) ∧
      A.rel Raw.sndIndex z (natObj D p) ∧ A.rel (Raw.runIndex c) z (natObj D R.one)) ↔
      Syntax R x p ∧ ¬Free R b x p := by
    constructor
    · rintro ⟨z,j,h,q,r⟩
      obtain ⟨z,rfl⟩ := (numbers _).mp j
      rw [A.values,R.fst_graph] at h
      rw [A.values,R.snd_graph] at q
      rw [A.values,R.graph] at r
      rw [h,q]
      exact (t R z).mp r
    intro k
    refine ⟨_,nat_mem D (R.pair x p),?_,?_,?_⟩
    · rw [A.values,R.fst_graph,R.left_pair]
    · rw [A.values,R.snd_graph,R.right_pair]
    rw [A.values,R.graph]
    apply (t R _).mpr
    simpa only [R.left_pair,R.right_pair] using k
  refine ⟨fun e => ⟨p,rfl,fun k => e (l.mpr k)⟩,?_⟩
  rintro ⟨r,e,q⟩ h
  obtain rfl := nat_inj D e
  exact q (l.mp h)

/-- 同槽覆盖和异槽交换都只在赋值域上要求。 -/
structure Slots (a : Obj D) (U : Update D) : Prop where
  replace : ∀ b x y w, mem y a → mem w a → updates U b x y w →
    ∀ z, mem z a → (updates U b x y z ↔ updates U b x w z)
  commute : ∀ b x c r, ¬(b=c ∧ x=r) → ∀ y w, mem y a → mem w a → updates U b x y w →
    (∀ z, mem z a → updates U c r y z →
      ∃ z', mem z' a ∧ updates U c r w z' ∧ updates U b x z z') ∧
    (∀ z', mem z' a → updates U c r w z' →
      ∃ z, mem z a ∧ updates U c r y z ∧ updates U b x z z')

variable {R}

theorem quantifier (d : Equations R a g atom U) (s : Slots a U)
    {b c : Bool} {x r p : M.N} (k : ¬(b=c ∧ x=r) → Independent D a g U b x p) :
    Independent D a g U b x (ex R (tag c) r p) := by
  intro y m w n t
  rw [d.quantifier _ _ _ _ m,d.quantifier _ _ _ _ n]
  by_cases h : b=c ∧ x=r
  · obtain ⟨rfl,rfl⟩ := h
    exact exists_congr fun z => and_congr_right fun l =>
      and_congr (s.replace _ _ _ _ m n t z l) Iff.rfl
  obtain ⟨f,j⟩ := s.commute _ _ _ _ h _ _ m n t
  constructor
  · rintro ⟨z,l,v,o⟩
    obtain ⟨z',l',v',e⟩ := f _ l v
    exact ⟨_,l',v',(k h z l z' l' e).mp o⟩
  rintro ⟨z',l',v',o⟩
  obtain ⟨z,l,v,e⟩ := j _ l' v'
  exact ⟨_,l,v,(k h z l z' l' e).mpr o⟩

def AtomicAgree (R : RawModel M.pred) (a : Obj D) (atom : Obj D → Obj D → Prop) (U : Update D) :=
  ∀ b x p y w, (∃ j, j < 3 ∧ R.left p = num R j) → Syntax R x p → ¬Free R b x p →
    mem y a → mem w a → updates U b x y w → (atom (natObj D p) y ↔ atom (natObj D p) w)

theorem progress (d : Equations R a g atom U) (s : Slots a U) (e : AtomicAgree R a atom U)
    {b : Bool} {x p : M.N} (v : Syntax R x p) (w : ¬Free R b x p)
    (ih : ∀ q, Child R p q → ¬Free R b x q → Independent D a g U b x q) :
    Independent D a g U b x p := by
  have a {j} (k : j < 3) (h : R.left p = num R j) : Independent D a g U b x p := by
    have eq : R.pair (num R j) (R.right p) = p := by rw [← h,R.pair_unpair]
    intro y m z n u
    have t := d.atomic j k (R.right p) y m
    have l := d.atomic j k (R.right p) z n
    rw [eq] at t l
    exact t.trans ((e b x p _ _ ⟨j,k,h⟩ v w m n u).trans l.symm)
  have one (j) (h : R.left p = num R j) : p = R.pair (num R j) (R.right p) := by
    rw [← h,R.pair_unpair]
  have two (j) (h : R.left p = num R j) : p = R.pair (num R j)
      (R.pair (R.left (R.right p)) (R.right (R.right p))) := by rw [R.pair_unpair,← h,R.pair_unpair]
  rcases v.root R with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,u,n,f⟩|⟨h,u,r,n,f⟩|⟨h,u,n,f⟩|⟨h,u,n,f⟩
  · exact a (by decide : 0 < 3) h
  · exact a (by decide : 1 < 3) h
  · exact a (by decide : 2 < 3) h
  · have t := ih _ u (by cases b <;> tauto)
    intro y m z l o
    have q : p = neg R (R.right p) := one _ h
    rw [q,d.negation _ _ m,d.negation _ _ l]
    exact not_congr (t _ m _ l o)
  · have t := ih _ u (by cases b <;> tauto)
    have k := ih _ r (by cases b <;> tauto)
    intro y m z l o
    rw [two _ h,d.conjunction _ _ _ m,d.conjunction _ _ _ l]
    exact and_congr (t _ m _ l o) (k _ m _ l o)
  · rw [two _ h]
    refine quantifier (c:=false) d s ?_
    intro k
    exact ih _ u (by cases b <;> simp at k <;> tauto)
  rw [two _ h]
  refine quantifier (c:=true) d s ?_
  intro k
  exact ih _ u (by cases b <;> simp at k <;> tauto)

include A in
theorem reads (v : W.has a) (w : W.has g) (u : ∀ b, LocalRow W (U b))
    (d : Equations R a g atom U) (s : Slots a U) (e : AtomicAgree R a atom U) :
    Reads R a g (updates U) := by
  refine ⟨d.negation,d.conjunction,d.quantifier,?_⟩
  intro b x p y z k l m n j
  have t := independent_slice R A v w u b x
  have i := (well_mem A.nums.omega).induct A.nums.omega t
  have r := i (by
    intro r q ih
    obtain ⟨r,rfl⟩ := (numbers _).mp q
    refine ⟨r,rfl,?_⟩
    rintro ⟨c,f⟩
    refine progress d s e c f ?_
    intro o h a
    have b : mem (natObj D o) (natObj D r) := (nat_lt _ _ _).mpr (by rw [R.less]; exact h.1)
    obtain ⟨z,t,b⟩ := ih _ (nat_mem D o) b
    obtain rfl := nat_inj D t
    exact b ⟨c.child R h,a⟩) _ (nat_mem D p)
  obtain ⟨q,r,t⟩ := r
  obtain rfl := nat_inj D r
  exact t ⟨k,l⟩ y m z n j

end R5NewClock.Proof
