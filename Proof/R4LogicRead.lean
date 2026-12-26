import R4LogicMatrix

/-! The same formula on two sorts of arithmetic. The input side will use
all internal numbers, and the readback side will use actual naturals. -/
namespace R4Logic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Reduct Formula Function
open R3Logic
open Nat.Partrec (Code)

structure Numbers {U X : Type} (V : Relation U) (w : U) (D : Data X) (e : X → U) : Prop where
  inj : Injective e
  range : ∀ t, Mem V t w ↔ ∃ i, e i = t
  zero : Index.Zero V (e D.z)
  succ : ∀ i j, Check.Succ V (e i) (e j) ↔ j = D.s i
  lt : ∀ i j, Mem V (e i) (e j) ↔ D.lt i j

def Reads {U X : Type} (V : Relation U) (e : X → U) (A : U) (g : X → X → X) :=
  ∀ i j k, op V A (e i) (e j) (e k) ↔ g i j = k

variable {U X : Type} {V : Relation U} {w A B : U} {D : Data X} {e : X → U}
namespace Numbers
variable (N : Numbers V w D e)
include N

theorem mem (i : X) : Mem V (e i) w := (N.range _).mpr ⟨i,rfl⟩

theorem some_iff (P : U → Prop) : someIn V w P ↔ ∃ i, P (e i) := by
  constructor
  · rintro ⟨t,l,p⟩
    obtain ⟨i,rfl⟩ := (N.range _).mp l
    exact ⟨i,p⟩
  exact fun ⟨i,h⟩ => ⟨e i,N.mem i,h⟩

theorem all_iff (P : U → Prop) : allIn V w P ↔ ∀ i, P (e i) := by
  constructor
  · exact fun h i => h _ (N.mem i)
  intro h t l
  obtain ⟨i,rfl⟩ := (N.range _).mp l
  exact h i

variable (add : Reads V e A D.add) (mul : Reads V e B D.mul)
include add mul

theorem pair_iff (i j k : X) : pairNum V w A B (e i) (e j) (e k) ↔ k = D.pair i j := by
  unfold Reads at add mul
  simp only [pairNum,N.some_iff,N.lt,add,mul,exists_and_left,exists_eq_left']
  by_cases h : D.lt i j
  · simp only [h,true_and,not_true_eq_false,false_and,or_false,(D.law i j).1 h,eq_comm]
  simp only [h,false_and,not_false_eq_true,true_and,false_or,(D.law i j).2 h,eq_comm]

theorem cell_iff (b h k v : X) :
    cell V w A B (e b) (e h) (e k) (e v) ↔ D.cell b h k v := by
  unfold Reads at add mul
  simp only [cell,N.some_iff,N.succ,N.lt,add,mul,Data.cell]

set_option maxHeartbeats 600000 in
theorem run_iff (p : Code) (i j : X) :
    run V w A B (e D.z) p (e i) (e j) ↔ D.exec p i j := by
  induction p generalizing i j with
  | zero => exact N.inj.eq_iff
  | succ => exact N.succ i j
  | left | right => simp only [run,Data.exec,N.some_iff,N.pair_iff add mul]
  | pair c d hc hd | comp c d hc hd =>
    simp only [run,Data.exec,N.some_iff,N.pair_iff add mul,hc,hd]
  | prec c d hc hd =>
    simp only [run,Data.exec,N.some_iff,N.all_iff,N.pair_iff add mul,N.cell_iff add mul,
      N.lt,N.succ,N.inj.eq_iff,hc,hd,exists_and_left,exists_eq_left]
  | rfind' c hc =>
    simp only [run,Data.exec,N.some_iff,N.all_iff,N.pair_iff add mul,N.lt,N.inj.eq_iff,hc,
      exists_eq_left,ne_eq]

theorem test_iff (p : ℕ) (i j : X) :
    test V w A B (e D.z) p (e i) (e j) ↔ D.test p i j := by
  simp only [test,Data.test,N.some_iff,N.pair_iff add mul,N.succ,N.run_iff add mul,
    exists_and_left,exists_eq_left]

theorem edge_iff (Q : Declared.Order) (i j : X) :
    edge V Q w A B (e D.z) (e i) (e j) ↔ D.edge Q i j := by
  unfold edge Descent.restrict Data.edge
  cases Q.dom <;> simp only [Descent.inside,N.test_iff add mul]
end Numbers

/-- Coordinate uniqueness does not require Extensionality. -/
theorem triple_inj {p x y z a b c : U} (h : Triple V p x y z) (k : Triple V p a b c) :
    x = a ∧ y = b ∧ z = c := by
  obtain ⟨u,f,g⟩ := h
  obtain ⟨t,r,s⟩ := k
  obtain ⟨rfl,e⟩ := g.injective s
  exact ⟨(f.injective r).1,(f.injective r).2,e⟩

variable {H : HeadData V} {g : Reduct.Num V → Reduct.Num V → Reduct.Num V}

theorem read_table (h : Tables V A g) : Reads V Subtype.val A g := by
  intro i j k
  constructor
  · rintro ⟨p,m,t⟩
    obtain ⟨u,v,s⟩ := h.1 p m
    obtain ⟨x,y,z⟩ := triple_inj s t
    rw [← Subtype.ext x,← Subtype.ext y]
    exact Subtype.ext z
  rintro rfl
  exact h.2 i j

theorem internal (J : HeadData V) :
    Numbers V J.omega (arith (BareRun.canonical J)) Subtype.val := by
  let N := BareNumbers.numbers J
  refine ⟨Subtype.val_injective,BoundedDef.numbers J,?_,?_,fun _ _ => Iff.rfl⟩
  · intro t l
    exact (N.zero_spec N.zero).mpr rfl ⟨t,J.closed (J.num_old N.zero) l⟩ l
  intro i j
  constructor
  · intro h
    apply (N.succ_spec i j).mp
    intro t
    exact (h t.val).trans (or_congr Iff.rfl ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩)
  intro q
  have r := (N.succ_spec i j).mpr q
  intro t
  constructor
  · intro l
    exact ((r ⟨t,J.closed (J.num_old j) l⟩).mp l).imp_right (congrArg Subtype.val)
  rintro (l|rfl)
  · exact (r ⟨t,J.closed (J.num_old i) l⟩).mpr (.inl l)
  exact (r _).mpr (.inr rfl)

theorem number_set (J : HeadData V) : NumberSet V J.omega := by
  let N := BareNumbers.numbers J
  refine ⟨J.least.1.1,J.least.1.2,?_⟩
  rw [(internal J).all_iff]
  intro i
  rcases N.pred i with rfl|⟨j,rfl⟩
  · exact .inl (internal J).zero
  exact .inr ⟨j.val,(internal J).mem j,((internal J).succ j _).mpr rfl⟩

theorem is_table (J : HeadData V) (h : Tables V A g) : table V J.omega A := by
  constructor
  · intro p m
    obtain ⟨i,j,t⟩ := h.1 p m
    exact ⟨_,(internal J).mem i,_,(internal J).mem j,_,(internal J).mem (g i j),t⟩
  simp only [(internal J).all_iff,(internal J).some_iff]
  exact fun i j => ⟨_,h.2 i j,fun k l => congrArg Subtype.val ((read_table h i j k).mp l)⟩

theorem is_equations (J : HeadData V)
    (add : Tables V A (arith (BareRun.canonical J)).add)
    (mul : Tables V B (arith (BareRun.canonical J)).mul) :
    equations V J.omega A B (arith (BareRun.canonical J)).z.val := by
  let R := BareNumbers.arithmetic J (BareNumbers.numbers J)
  have a := read_table add
  have b := read_table mul
  unfold Reads at a b
  simp only [equations,(internal J).all_iff,(internal J).succ,a,b]
  refine fun i => ⟨R.add_zero i,R.mul_zero i,?_⟩
  rintro j _ rfl u v
  constructor
  · rintro rfl rfl
    exact R.add_step i j
  rintro rfl rfl
  exact (R.mul_step i j).symm

#print axioms Numbers.edge_iff
#print axioms is_equations
end R4Logic
