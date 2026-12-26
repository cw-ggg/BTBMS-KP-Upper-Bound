import R5TruthArithmeticEnd
import R5TruthArithmeticClose
import R5UpperCheckerTape

/-! 检验器的原算术叶与同一张外层真值表。 -/
set_option autoImplicit false
namespace R5TruthArithmetic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function BoundedDef Parse Truth Formula
open R5AdmissibleModel R5AdmissibleSemantics R5UpperTruth GapStudy.ThreeSort.Arithmetic
noncomputable section

/-- number 的原参数，保留 liftFormula 前的两类公式。 -/
def Source (a : R5UpperChecker.Aux) (p : Formula) :=
  p=paAt a.1 ∨ p=inductionOn lessIndex ∨ a.2.2.1.arith ∧ ¬a.2.2.1.free true a.2.1 ∧
    p=comprehension a.1 a.2.1 a.2.2.1

theorem source_iff (a : R5UpperChecker.Aux) (q : Formula) :
    R5UpperChecker.number a q ↔ ∃p, Source a p ∧ q=liftFormula p := by
  rcases a with ⟨x,y,b,c⟩
  constructor
  · rintro (e|e|⟨m,l,e⟩)
    · exact ⟨_,.inl rfl,e⟩
    · exact ⟨_,.inr (.inl rfl),e⟩
    exact ⟨_,.inr (.inr ⟨m,l,rfl⟩),e⟩
  rintro ⟨p,rfl|rfl|⟨m,l,rfl⟩,rfl⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  exact .inr (.inr ⟨m,l,rfl⟩)

theorem base_iff (p : Formula) : (∃a, Source a p) ↔ Base paBase p := by
  constructor
  · rintro ⟨a,rfl|rfl|⟨m,l,rfl⟩⟩
    · exact .number (paAt_range ▸ Set.mem_range_self _)
    · exact .induction
    exact .comp m l
  intro h
  cases h with
  | number e =>
    rw [← paAt_range] at e
    obtain ⟨x,rfl⟩ := e
    exact ⟨(x,0,.eq 0 0,.eq 0 0),.inl rfl⟩
  | induction => exact ⟨(0,0,.eq 0 0,.eq 0 0),.inr (.inl rfl)⟩
  | @comp b x y m l => exact ⟨(x,y,b,b),.inr (.inr ⟨m,l,rfl⟩)⟩

theorem source_leaf {a p} (h : Source a p) : R5UpperChecker.Leaf (liftFormula p) :=
  .inl ((R5UpperChecker.number_iff _).mp ⟨a,(source_iff _ _).mpr ⟨p,h,rfl⟩⟩)

variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V} (A : R5UpperTruth.Frame L)
  {G : L.M} (J : A.Context G) {n f : Obj V}

/-- 只检查源语法、参数界、槽号和纯隶属树。 -/
def Code (V : Relation U) (n f : U) (p : Formula) :=
  ∃ σ, (∀i, Mem V (σ i) n) ∧ (Build V n σ (sealedLine p) f ∨
    ∃ b, p.bound ≤ b ∧ Build V n σ (line b p) f)

def extra : R5UpperKB.Leaves := fun {_} [_] {W} _ _ n f =>
  ∃a p, Source a p ∧ Code (inL W) n f p

theorem reads {p : Formula} (h : Base paBase p) (e : Code (inL V) n f p)
    (wf : Well (inL V) f n) : TrueLine (inL V) A.c A.d A.t J.v n f := by
  obtain ⟨σ,k,r⟩ := e
  intro v m _ t
  have u (i) : ∃ x : A.C, Graph.Entry (inL V) v (σ i) x.val := by
    obtain ⟨y,my,q⟩ := t.1 _ (k i)
    exact ⟨⟨y,my⟩,q⟩
  choose ρ match' using u
  rcases r with r|⟨b,l,r⟩
  · have a := interpret L.H.innerCore A.row r wf.root.1 k
    exact (a.2 v m ((fits_iff A.row m).mp t) ρ match').mpr ((sealed_iff A _ _).mpr
      ((Bare.Reglue.arithmetic L.original).base p h))
  have a := interpret L.H.innerCore A.row r wf.root.1 k
  exact (a.2 v m ((fits_iff A.row m).mp t) ρ match').mpr (base_true A l h ρ)

theorem sound : R5UpperKB.LeafSound extra := by
  rintro X _ W B F E K n f ⟨a,p,h,e⟩ wf
  exact reads F K ((base_iff _).mp ⟨a,h⟩) e wf

theorem produce {p : Formula} (h : Base paBase p) {b : ℕ} (l : p.bound ≤ b)
    (fin : FiniteOrd (inL V) n) {σ : ℕ → Obj V} (k : ∀i, Mem (inL V) (σ i) n) :
    ∃f, Build (inL V) n σ (line b p) f ∧ extra L A n f ∧ Well (inL V) f n := by
  obtain ⟨a,s⟩ := (base_iff _).mpr h
  obtain ⟨f,r⟩ := build L.H.innerCore (line_matrix b p) fin σ
  exact ⟨f,r,⟨a,p,s,σ,k,.inr ⟨b,l,r⟩⟩,(interpret L.H.innerCore A.row r fin k).1⟩

/-- 直接在 J.n 读回闭包。不需要常量槽恰含 HC 或任何特定程序图。 -/
theorem at_context (p : Formula) (r : Build (inL V) J.n J.σ (sealedLine p) f) :
    Graph.Entry (inL V) A.t f J.v ↔ Valid (test L) (Reals L.source) p :=
  ((interpret L.H.innerCore A.row r J.fin J.slots).2 J.v J.mv J.len J.ρ J.fit).trans
    (sealed_iff A p J.ρ)

theorem closed {p : Formula} (h : Base paBase p) : ∃f,
    Build (inL V) J.n J.σ (sealedLine p) f ∧ extra L A J.n f ∧ Well (inL V) f J.n ∧
    TrueLine (inL V) A.c A.d A.t J.v J.n f ∧ Graph.Entry (inL V) A.t f J.v := by
  obtain ⟨a,s⟩ := (base_iff _).mpr h
  obtain ⟨f,r⟩ := build L.H.innerCore (sealed_matrix p) J.fin J.σ
  have e : extra L A J.n f := ⟨a,p,s,J.σ,J.slots,.inl r⟩
  have w := (interpret L.H.innerCore A.row r J.fin J.slots).1
  have u := sound L A G J J.n f e w
  exact ⟨f,r,e,w,u,u J.v J.mv (fun _ m => m) ((fits_iff A.row J.mv).mpr J.len)⟩

theorem checked_number {a q} (h : R5UpperChecker.number a q) :
    R5UpperChecker.Leaf q ∧ ∃p f, Source a p ∧ q=liftFormula p ∧
      Build (inL V) J.n J.σ (sealedLine p) f ∧ extra L A J.n f ∧ Well (inL V) f J.n ∧
      TrueLine (inL V) A.c A.d A.t J.v J.n f ∧ Graph.Entry (inL V) A.t f J.v := by
  obtain ⟨p,s,rfl⟩ := (source_iff _ _).mp h
  obtain ⟨f,t⟩ := closed A J ((base_iff p).mp ⟨a,s⟩)
  exact ⟨source_leaf s,p,f,s,rfl,t⟩

theorem record_leaf {c : R5AdmissibleRoot.Checker} (B : R5UpperKB.Machine.Parts c) :
    let p := comprehension 0 0 (matrix (fuel B))
    R5UpperChecker.Leaf (liftFormula p) ∧ ∃f,
      Build (inL V) J.n J.σ (sealedLine p) f ∧ extra L A J.n f ∧ Well (inL V) f J.n ∧
      TrueLine (inL V) A.c A.d A.t J.v J.n f ∧ Graph.Entry (inL V) A.t f J.v := by
  have h := matrix_base (fuel B)
  obtain ⟨a,s⟩ := (base_iff _).mpr h
  exact ⟨source_leaf s,closed A J h⟩

/-- 对并类的使用不依赖 特定的 J 或头。 -/
def join (other : R5UpperKB.Leaves) : R5UpperKB.Leaves := fun L A n f => extra L A n f ∨ other L A n f

theorem joined {other : R5UpperKB.Leaves} (h : R5UpperKB.LeafSound other) :
    R5UpperKB.LeafSound (join other) := by
  intro X _ W B F E K n f e w
  exact e.elim (fun p => sound B F E K n f p w) (fun p => h B F E K n f p w)
end
end R5TruthArithmetic
