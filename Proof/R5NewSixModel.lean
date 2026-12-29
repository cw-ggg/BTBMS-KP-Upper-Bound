import R5NewSixRead
import ZThree.DoubleSubmodel

/-! 通过原标签和两类隶属建立截断模型同构。允许改变数域上的程序表。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
noncomputable section
namespace R5NewClock.Proof.Six
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation
open Second Function
variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    {D : Basis M} [OrderedBasis D] {W : Scope D} (A : Frame W)
    {B : Bool → Obj D} {V : Obj D → Obj D → Obj D → Prop} {t : Obj D}

/-- 实现某一标签的所有个体恰由对应类型给出。 -/
def classify {X : Type} (f : X → Obj D) (l : ∀ x, mem (f x) (B false))
    (h : Injective f) {P : Person B → Prop} (e : ∀ z, P z ↔ ∃ x, z.val = f x) :
    X ≃ {z // P z} :=
  Equiv.ofBijective (fun x => ⟨⟨f x,l x⟩,(e _).mpr ⟨x,rfl⟩⟩) (by
    constructor
    · intro x y b
      exact h (congrArg (fun z : {z // P z} => z.val.val) b)
    intro z
    obtain ⟨x,p⟩ := (e _).mp z.property
    exact ⟨x,Subtype.ext (Subtype.ext p.symm)⟩)

variable (T : Tags R A B V t) (u : ℕ → M.N) (small : ∀ k, k < 5 → u k = num R k)

def numbers : M.N ≃ Tagged.dom (rel B V u) 0 :=
  classify T.N T.num_in T.inj (P:=fun z => rel B V u 0 z z) fun z => by
    rw [rel,small 0 (by decide)]; exact T.gateN _ z.property

def reals : A.view.R ≃ Tagged.dom (rel B V u) 1 :=
  classify T.X T.real T.injX (P:=fun z => rel B V u 1 z z) fun z => by
    rw [rel,small 1 (by decide)]; exact T.gateX _ z.property

def families : {f // A.region t f} ≃ Tagged.dom (rel B V u) 2 :=
  classify (fun f : {f // A.region t f} => T.Y f.val) (fun f => T.family _ f.property)
    (fun _ _ h => Subtype.ext (T.injY h)) (P:=fun z => rel B V u 2 z z) fun z => by
      rw [rel,small 2 (by decide),T.gateY _ z.property,Subtype.exists]
      simp only [exists_prop]

include T small

theorem member (i : M.N) (r : A.view.R) :
    rel B V u 3 (numbers R A T u small i).val (reals R A T u small r).val ↔ A.view.lower i r := by
  rw [rel,small 3 (by decide)]
  exact T.member i r

theorem upper (r : A.view.R) (f : {f // A.region t f}) :
    rel B V u 4 (reals R A T u small r).val (families R A T u small f).val ↔
      A.view.upper r f.val := by
  rw [rel,small 4 (by decide)]
  exact T.upper r f.val f.property

variable (fam : ∃ f, A.region t f)
include fam

theorem sorted : Tagged.Sorted (rel B V u) := by
  let n := numbers R A T u small
  let r := reals R A T u small
  let f := families R A T u small
  obtain ⟨a,b⟩ := fam
  refine ⟨M.num.map n,A.view.real.map r,⟨f ⟨a,b⟩⟩,?_,?_⟩
  · intro x y h
    obtain ⟨x,rfl⟩ := r.surjective x
    obtain ⟨y,rfl⟩ := r.surjective y
    apply congrArg r
    exact A.view.real_ext fun i => (member R A T u small i x).symm.trans
      ((h (n i)).trans (member R A T u small i y))
  intro x y h
  obtain ⟨x,rfl⟩ := f.surjective x
  obtain ⟨y,rfl⟩ := f.surjective y
  apply congrArg f
  exact Subtype.ext (A.view.fam_ext fun i => (upper R A T u small i x).symm.trans
    ((h (r i)).trans (upper R A T u small i y)))

def model (Q : ℕ → M.N → M.N → Prop) : Model :=
  { Double.restrict A.view (A.region t) fam with pred := Q }

def iso (Q : ℕ → M.N → M.N → Prop)
    (run : ∀ k i j, V (natObj D (u (5+k))) (T.N i) (T.N j) ↔ Q k i j) :
    Iso (model A fam Q) (Tagged.model (sorted R A T u small fam)) where
  n := numbers R A T u small
  r := reals R A T u small
  f := families R A T u small
  rel := run
  low := member R A T u small
  high := upper R A T u small

theorem statement (Q : ℕ → M.N → M.N → Prop)
    (run : ∀ k i j, V (natObj D (u (5+k))) (T.N i) (T.N j) ↔ Q k i j) (p : Full) :
    Second.Valid (rel B V u) (fun _ => True) (Tagged.statement p) ↔
      ∀ ρ : ThreeSort.Env (model A fam Q), p.eval ρ :=
  (Tagged.statement_iff (sorted R A T u small fam) ⟨fun _ => False,trivial⟩ p).trans
    ((iso R A T u small fam Q run).valid p)

omit T small fam in
theorem first (p : Full) : (Tagged.statement p).firstOrder := by
  simp only [Tagged.statement,Formula.imp,Formula.firstOrder,Tagged.guards_first,
    Tagged.code_first,and_self]

end R5NewClock.Proof.Six
