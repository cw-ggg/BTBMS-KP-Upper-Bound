import R5TruthArithmeticBase
set_option autoImplicit false
namespace R5TruthArithmetic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function BoundedDef Parse Truth Formula
open R5AdmissibleModel R5AdmissibleSemantics R5UpperTruth OrdinalBridge
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V} (A : R5UpperTruth.Frame L)

/-! 在原两类语言中显式写出任意内部号的肯定记录。3 和 1 是下降式的两个端点，
5 和 6 是完整头的域标记和比较程序号。 -/
def pack (i j b : ℕ) : Formula := .and (.rel Raw.fstIndex b i) (.rel Raw.sndIndex b j)

def positive (k e x y : ℕ) : Formula := .ex 9 (.and (pack x y 9)
  (.ex 10 (.and (pack e 9 10) (.ex 11 (.rel k 10 11)))))

def domain (k x : ℕ) : Formula := alt (.rel Raw.zeroIndex x 5)
  (.ex 8 (.and (.rel Raw.succIndex 8 5) (positive k 8 x x)))

def edge (k : ℕ) : Formula := .and (domain k 3) (.and (domain k 1) (positive k 6 3 1))

variable {ρ : ℕ → N L} {D : (N L → Prop) → Prop} {η : ℕ → N L → Prop}

theorem pack_real (i j b) : (pack i j b).Real (test L) D ρ η ↔
    (kit L).pair (ρ i) (ρ j)=ρ b := by
  change R5UpperKB.E L Raw.fstIndex (ρ b) (ρ i) ∧ R5UpperKB.E L Raw.sndIndex (ρ b) (ρ j) ↔ _
  rw [R5UpperKB.left,R5UpperKB.right]
  have eq := BareRun.equations (BareRun.canonical L.original)
  constructor
  · rintro ⟨e,f⟩
    rw [e,f]; exact eq.pair_unpair _
  intro e
  rw [← e]
  exact ⟨(eq.left_pair _ _).symm,(eq.right_pair _ _).symm⟩

theorem positive_real (k e x y) (he : e<9) (hx : x<9) (hy : y<9) :
    (positive k e x y).Real (test L) D ρ η ↔ ∃t, Yes k (ρ e) (ρ x) (ρ y) t := by
  simp (disch:=omega) only [positive,Real,pack_real,update_self,update_of_ne,Yes,exists_eq_left']

theorem zero_real (x y : N L) : test L Raw.zeroIndex x y ↔ y=(kit L).zero :=
  (BareRun.correct (BareRun.canonical L.original) _ x y).trans
    ((BareRun.structureOf (BareRun.canonical L.original)).zero_graph _ _)

theorem succ_real (x y : N L) : test L Raw.succIndex x y ↔ y=(kit L).S x := R5UpperKB.next L x y

theorem domain_real (k x) (hx : x<8) :
    (domain k x).Real (test L) D ρ η ↔ Dom k (ρ 5) (ρ x) := by
  simp (disch:=omega) only [domain,real_alt,Real,zero_real,succ_real,Dom,positive_real,
    update_self,update_of_ne]

theorem edge_real (k) : (edge k).Real (test L) D ρ η ↔ Edge k (ρ 5) (ρ 6) (ρ 3) (ρ 1) := by
  simp (disch:=decide) only [edge,Real,domain_real,positive_real,Edge]

def matrix (k : ℕ) : Formula := .ex 3 (.ex 1 (.and (pack 3 1 0) (edge k)))

theorem matrix_real (k) : (matrix k).Real (test L) D ρ η ↔
    Edge k (ρ 5) (ρ 6) ((kit L).left (ρ 0)) ((kit L).right (ρ 0)) := by
  simp (disch:=decide) only [matrix,Real,edge_real,pack_real,update_self,update_of_ne]
  have eq := BareRun.equations (BareRun.canonical L.original)
  constructor
  · rintro ⟨x,y,e,h⟩
    rw [← e]
    exact (show Edge k (ρ 5) (ρ 6) ((kit L).left ((kit L).pair x y))
        ((kit L).right ((kit L).pair x y)) from by
      unfold kit at *; rwa [eq.left_pair,eq.right_pair])
  exact fun h => ⟨_,_,eq.pair_unpair _,h⟩

theorem matrix_base (k) : Base paBase (comprehension 0 0 (matrix k)) := by
  apply Base.comp <;> simp [matrix,edge,domain,positive,pack,alt,Formula.arith,Formula.free]

variable {c : R5AdmissibleRoot.Checker} (B : R5UpperKB.Machine.Parts c)

abbrev fuel := indexOf B.fuel.code

def SameHead (h : N L) (σ : ℕ → N L) :=
  σ 5=(kit L).left ((kit L).right h) ∧ σ 6=(kit L).right ((kit L).right h)

theorem record (h : N L) (m : SameHead h ρ) :
    (edge (fuel B)).Real (test L) D ρ η ↔ ∃t, R5UpperKB.Record L B h (ρ 3) (ρ 1) t := by
  rw [edge_real,m.1,m.2]
  exact edge_iff (fuel B) h _ _

theorem real_graph (h : N L) (m : SameHead h ρ) :
    ∃X, Reals L.source X ∧ ∀x y : N L, X ((kit L).pair x y) ↔ ∃t, R5UpperKB.Record L B h x y t := by
  have model := Bare.Reglue.arithmetic L.original
  obtain ⟨Y,p⟩ := model.existsSet
  obtain ⟨X,r,w⟩ := model.base _ (matrix_base (fuel B)) ρ (fun _ => Y) (fun _ => p)
  refine ⟨X,r,fun x y => ?_⟩
  have q := (real_all _ _).mp w ((kit L).pair x y)
  have eq := BareRun.equations (BareRun.canonical L.original)
  simp (disch:=decide) only [Real,real_imp,matrix_real,update_self,update_of_ne,m.1,m.2,
    kit,eq.left_pair,eq.right_pair] at q
  exact (Iff.intro q.1 q.2).trans (edge_iff (fuel B) h x y)

/-- 目标原子只读取两个端点和两个内部程序参数。 -/
theorem free_edge {i : ℕ} (k) (h : (edge k).free false i) : i=3 ∨ i=1 ∨ i=5 ∨ i=6 := by
  simp only [edge,domain,positive,pack,alt,Formula.free,forall_const,true_and] at h
  grind only

theorem no_sets {i : ℕ} (k) : ¬(edge k).free true i := by
  simp [edge,domain,positive,pack,alt,Formula.free]

theorem body_edge (h : N L) (m : SameHead h ρ) (σ : ℕ → A.C)
    (w : σ 3=omegaC A) (z : σ 0=headC A)
    (a : σ (num 3)=numC A (ρ 3)) (b : σ (num 1)=numC A (ρ 1))
    (d : σ (num 5)=numC A (ρ 5)) (e : σ (num 6)=numC A (ρ 6)) :
    EdgeCode.Sat (carrier A) (body (edge (fuel B))) σ ↔
      ∃t, R5UpperKB.Record L B h (ρ 3) (ρ 1) t := by
  refine (body_real A _ σ ρ (fun _ _ => False) w z ?_
    (fun _ k => (no_sets _ k).elim)).trans (record B h m)
  intro i t
  rcases free_edge _ t with rfl|rfl|rfl|rfl <;> assumption

/-- 同一个头得到 M 的集合图和 N 的配对实数，二者恰好读取同一批内部边。 -/
theorem graphs (h : N L) : ∃G : L.M, ∃X, Reals L.source X ∧
    (∀x y : N L, Graph.Entry (inL V) G.val x.val y.val ↔ ∃t, R5UpperKB.Record L B h x y t) ∧
    (∀x y : N L, X ((kit L).pair x y) ↔ Graph.Entry (inL V) G.val x.val y.val) ∧
    (∀ (τ : ℕ → N L) (σ : ℕ → A.C), SameHead h τ → σ 3=omegaC A → σ 0=headC A →
      σ (num 3)=numC A (τ 3) → σ (num 1)=numC A (τ 1) →
      σ (num 5)=numC A (τ 5) → σ (num 6)=numC A (τ 6) →
      (EdgeCode.Sat (carrier A) (body (edge (fuel B))) σ ↔
        Graph.Entry (inL V) G.val (τ 3).val (τ 1).val)) := by
  obtain ⟨G,g⟩ := R5UpperKB.graph_record B L A h
  let τ := fun i : ℕ => if i=5 then (kit L).left ((kit L).right h) else (kit L).right ((kit L).right h)
  obtain ⟨X,r,u⟩ := real_graph B h (ρ:=τ) ⟨rfl,rfl⟩
  exact ⟨G,X,r,g,fun x y => (u x y).trans (g x y).symm,
    fun _ σ m w z a b d e => (body_edge A B h m σ w z a b d e).trans (g _ _).symm⟩

/-- 保留原下降式的图、全函数及唯一值部分，只把最后的域和边改作记录式。 -/
def descending (k : ℕ) : Formula :=
  .exSet 0 (.all 0 (.ex 1 (.and (Descent.entry 0 1) (.and
    (.all 2 (.imp (Descent.entry 0 2) (.eq 1 2)))
    (.ex 2 (.ex 3 (.and (.rel Raw.succIndex 0 2) (.and (Descent.entry 2 3) (edge k)))))))))

theorem descent_real (h : N L) (m : SameHead h ρ) :
    (descending (fuel B)).Real (test L) D ρ η ↔
    ∃X, D X ∧ Descent.Path (test L) (fun y x => ∃t, R5UpperKB.Record L B h y x t) X := by
  simp (disch:=decide) only [descending,Real,real_all,real_imp,Descent.entry_real,edge_real,
    update_self,update_of_ne,m.1,m.2,OmegaY.PTO.Gap.Descent.Path]
  simp only [show ∀x y, Edge (fuel B) ((kit L).left ((kit L).right h))
    ((kit L).right ((kit L).right h)) x y ↔ ∃t, R5UpperKB.Record L B h x y t from
      fun x y => edge_iff _ _ x y]

end
end R5TruthArithmetic
