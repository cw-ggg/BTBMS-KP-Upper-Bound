import R5TRClockWords

/-! Ordered sums, products and the cut chart of §7. -/
set_option autoImplicit false
namespace R5TRClock
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local R5AdmissibleDomain
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} (G : Ground M) (A B : Axis M)

def tagged (t : M.R) : Axis M where
  has x := ∃ y, A.has y ∧ G.pair t y = x
  lt x y := ∃ u v, A.lt u v ∧ G.pair t u = x ∧ G.pair t v = y

theorem tagLt (t u v : M.R) : (tagged G A t).lt (G.pair t u) (G.pair t v) ↔ A.lt u v := by
  constructor
  · rintro ⟨x,y,r,h,k⟩
    obtain rfl := (G.pair_eq h).2
    obtain rfl := (G.pair_eq k).2
    exact r
  exact fun h => ⟨_,_,h,rfl,rfl⟩

theorem tagPaid (h : Paid A) (t : M.R) : Paid (tagged G A t) := by
  constructor
  · constructor
    · intro X Γ x a
      exact exR fun _ r _ b => (h.low.has b).and (G.pair_def (Term.const _) b (r.real a))
    intro X Γ x y a b
    refine exR ?_
    intro Y Δ π r u c
    refine exR ?_
    intro Z Θ ρ k v d
    exact (h.low.lt (k.real c) d).and ((G.pair_def (Term.const t) (k.real c)
      ((r.trans k).real a)).and (G.pair_def (Term.const t) d ((r.trans k).real b)))
  · constructor
    · rintro _ ⟨x,a,rfl⟩ r
      exact h.order.irrefl _ a ((tagLt G A t _ _).mp r)
    · rintro _ _ _ ⟨x,a,rfl⟩ ⟨y,b,rfl⟩ ⟨z,c,rfl⟩
      simp only [tagLt]
      exact h.order.trans _ _ _ a b c
    rintro _ _ ⟨x,a,rfl⟩ ⟨y,b,rfl⟩
    rw [tagLt,tagLt]
    exact (h.order.tri _ _ a b).imp_right fun l => l.imp_left (congrArg _)
  rintro F ⟨_,⟨x,a,rfl⟩,b⟩
  obtain ⟨Y,d⟩ := unary_family G.low (P:=fun y => G.edge F t y)
    (fun s => G.edge_def (Term.const _) (Term.const _) s)
  obtain ⟨y,c,m,r⟩ := h.wf Y ⟨x,a,(d _).mpr b⟩
  refine ⟨_,⟨y,c,rfl⟩,(d _).mp m,?_⟩
  rintro _ ⟨z,e,rfl⟩ l u
  exact r _ e ((tagLt G A t _ _).mp l) ((d _).mpr u)

def append : Axis M where
  has x := A.has x ∨ B.has x
  lt x y := (A.has x ∧ (B.has y ∨ A.lt x y)) ∨ (B.has x ∧ B.has y ∧ B.lt x y)

theorem appendPaid (a : Paid A) (b : Paid B) (apart : ∀ x, A.has x → ¬B.has x) :
    Paid (append A B) := by
  have l {x y} (h : A.has x) (k : A.has y) : (append A B).lt x y ↔ A.lt x y := by
    simp only [append,h,apart _ k,false_or,false_and,true_and,and_false,or_false]
  have r {x y} (h : B.has x) (k : B.has y) : (append A B).lt x y ↔ B.lt x y := by
    simp only [append,h,k,show ¬A.has x from fun v => apart _ v h,false_or,false_and,true_and]
  have m {x y} (h : A.has x) (k : B.has y) : (append A B).lt x y := .inl ⟨h,.inl k⟩
  have n {x y} (h : B.has x) (k : A.has y) : ¬(append A B).lt x y := by
    rintro (⟨t,_⟩|⟨_,t,_⟩)
    · exact apart _ t h
    exact apart _ k t
  refine ⟨⟨fun t => (a.low.has t).or (b.low.has t),fun t u =>
    ((a.low.has t).and ((b.low.has u).or (a.low.lt t u))).or
    ((b.low.has t).and ((b.low.has u).and (b.low.lt t u)))⟩,?_,?_⟩
  · constructor
    · rintro x (h|h) p
      · exact a.order.irrefl _ h ((l h h).mp p)
      exact b.order.irrefl _ h ((r h h).mp p)
    · rintro x y z (h|h) (k|k) (s|s) p q
      · exact (l h s).mpr (a.order.trans _ _ _ h k s ((l h k).mp p) ((l k s).mp q))
      · exact m h s
      · exact (n k s q).elim
      · exact m h s
      · exact (n h k p).elim
      · exact (n h k p).elim
      · exact (n k s q).elim
      exact (r h s).mpr (b.order.trans _ _ _ h k s ((r h k).mp p) ((r k s).mp q))
    rintro x y (h|h) (k|k)
    · rw [l h k,l k h]; exact a.order.tri _ _ h k
    · exact .inl (m h k)
    · exact .inr (.inr (m k h))
    rw [r h k,r k h]; exact b.order.tri _ _ h k
  intro F e
  by_cases q : ∃ x, A.has x ∧ M.upper x F
  · obtain ⟨x,h,t,u⟩ := a.wf F q
    refine ⟨x,.inl h,t,?_⟩
    rintro y (k|k) p
    · exact u _ k ((l k h).mp p)
    exact (n k h p).elim
  obtain ⟨y,c,d⟩ := e
  obtain ⟨x,h,t,u⟩ := b.wf F ⟨y,Or.resolve_left c (fun v => q ⟨y,v,d⟩),d⟩
  refine ⟨x,.inr h,t,?_⟩
  rintro z (k|k) p
  · exact fun v => q ⟨z,k,v⟩
  exact u _ k ((r k h).mp p)

def sum := append (tagged G A (G.numeral G.zero)) (tagged G B (G.numeral G.one))

theorem sumPaid (a : Paid A) (b : Paid B) : Paid (sum G A B) := by
  apply appendPaid _ _ (tagPaid G _ a _) (tagPaid G _ b _)
  rintro _ ⟨_,_,rfl⟩ ⟨_,_,e⟩
  exact G.ar.succ_ne _ (G.numeral_inj (G.pair_eq e).1)

def point : Axis M := ⟨fun x => x = G.numeral G.zero,fun x y => x ≠ x ∧ y = y⟩

theorem pointPaid : Paid (point G) := by
  refine ⟨⟨fun t => Simple.eqR t (Term.const _),fun t u =>
    (Simple.eqR t t).neg.and (Simple.eqR u u)⟩,?_,?_⟩
  · exact ⟨fun _ _ h => h.1 rfl,fun _ _ _ _ _ _ h => (h.1 rfl).elim,
      fun _ _ a b => .inr (.inl (Eq.trans a (Eq.symm b)))⟩
  rintro F ⟨x,a,b⟩
  exact ⟨x,a,b,fun _ _ h => (h.1 rfl).elim⟩

def product : Axis M := Axis.lex (standard G) A B

theorem productPaid (w : HasW G) (a : Paid A) (b : Paid B) : Paid (product G A B) := by
  obtain ⟨C,rfl,h⟩ := full w
  have q := Axis.lex_good (B:=C) (S:=A) (T:=B) ⟨fun _ _ => h _,a.order,a.wf⟩
    ⟨fun _ _ => h _,b.order,b.wf⟩ b.low
  exact ⟨Axis.defined_lex C a.low b.low,q.linear,q.wf⟩

def numbers := Axis.naturals (standard G)

theorem numbersPaid : Paid (numbers G) :=
  ⟨Axis.nat_def _,(Axis.nat_good _).linear,(Axis.nat_good _).wf⟩

/-- The first tag is reserved for end-padding. The second is a paid colour. -/
def stop := G.pair (G.numeral G.zero) (G.numeral G.zero)
def embed (x : M.R) := G.pair (G.numeral G.one) x

def words := Words.axis G (sum G (point G) A) (stop G)

theorem wordsPaid (a : Paid A) : Paid (words G A) :=
  Words.paid G _ _ (sumPaid G _ _ (pointPaid G) a)

/-- In the sum of earlier and new colours, an event word must contain
a letter from the new summand. The test allows the new axis to be empty. -/
def involves (w : M.R) := ∃ i x, B.has x ∧ G.col w i = embed G (embed G x)

theorem involvesLow (b : Paid B) : Unary (M:=M) (involves G B) := by
  intro X Γ w a
  refine exN ?_
  intro Y Δ π r i c
  refine exR ?_
  intro Z Θ ρ k x t
  have tag : Real Θ (fun _ => G.numeral G.one) := Real.const _
  exact (b.low.has t).and ((G.col_def (real ((r.trans k).real a)) (num (k.num c))).eq
    (tag.pair G (tag.pair G (real t))))

def sides := sum G (point G) (point G)

def cuts := sum G (product G (filter (words G (sum G A B)) (involves G B)) (sides G)) (point G)

theorem cutsPaid (w : HasW G) (a : Paid A) (b : Paid B) : Paid (cuts G A B) :=
  sumPaid G _ _ (productPaid G _ _ w
    ((wordsPaid G _ (sumPaid G _ _ a b)).filter G (involvesLow G _ b))
    (sumPaid G _ _ (pointPaid G) (pointPaid G))) (pointPaid G)

/-- Preparation, one cell for every internal number, closure. -/
def block := sum G (point G) (sum G (numbers G) (point G))

/-- A preparation cell, one block per name and a union cell. -/
def cells (names : Axis M) :=
  sum G (point G) (sum G (product G names (block G)) (point G))

theorem cellsPaid (w : HasW G) {names : Axis M} (p : Paid names) : Paid (cells G names) := by
  have s := pointPaid G
  have b : Paid (block G) := sumPaid G _ _ s (sumPaid G _ _ (numbersPaid G) s)
  exact sumPaid G _ _ s (sumPaid G _ _ (productPaid G _ _ w p b) s)

def schedule (names : Axis M) := product G (cuts G A B) (cells G names)

theorem schedulePaid (w : HasW G) {names : Axis M} (p : Paid names) (a : Paid A) (b : Paid B) :
    Paid (schedule G A B names) := productPaid G _ _ w (cutsPaid G _ _ w a b) (cellsPaid G w p)

end
end R5TRClock
