import R5TranslateNumberActual
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5TranslateNumber
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation R5TranslateVerified
open R5TranslateEnd (mark digits)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
  [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L))
  {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)
open OneY.PairPTO.ACA.Second
open R5TranslatePool (Diagram AtomRule)
open R5UpperChecker (checker)
open R5TranslateRows (Decoder)
open R5TranslateProgram (program Data DiagramFor OtherLeaves I OpenLeaf)
open R5TranslateSymbols (P ruleFor fuel)
open R5TranslatePool (Single Supplies)
open R5TranslateRows (ValidAt Shifts cap width budget rank)
open R5AdmissibleSemantics (TrueLine PropAx)
open R5TranslateLeaves (X Y Body)
open R5UpperChecker (pr_number)

variable {R J} {h d i : N L} {b : Bool} {A : AtomRule (inL V)}
    {Q : DiagramFor J R A h d} {f : Obj V} {n : N L} {σ : Env L}

def Used (J : F.Context G) (R : RawModel (E L)) (A : AtomRule (inL V)) (h d z : N L) :=
  Form.Uses R z (Outside R J A d (R.right (R.right h)))

/-- 五个固定号的数学规格另列。原子读值只查这次出现的目录外位置。 -/
structure Local (J : F.Context G) (R : RawModel (E L)) (A : AtomRule (inL V)) (h d : N L)
    (Q : DiagramFor J R A h d) (u : N L) : Prop where
  pair : X R u = R.zero → Linked R (paProg.val R (X R u)) (R.left u) →
    ∀ z, Used J R A h d z (Form.fixed (liftF PA.axiomPair))
  raw : ∀ z, z < X R u → X R u = R.S z → Plain R (R.left z) → Plain R (R.right z) →
    Linked R (T.eval R T.sentence z) (R.left u) →
    Laws R P (R.left z) (R.right z) ∧ Used J R A h d z Form.sentence
  ind : Linked R (T.eval R T.inductionSchema (R.right u)) (R.left u) →
    ∀ z, Used J R A h d z (Form.fixed (inductionOn lessIndex))
  matrix : Matrix R (Y R u) (Body R u) → Linked R (T.eval R T.compSchema (R.right u)) (R.left u) →
    MatrixRead J Q (Y R u) (Body R u)

variable (a : Data J R program h b d) (one : Single A)
include a

theorem needs {u : N L} (ar : Arithmetic R) (v : Local J R A h d Q u) : Needs J Q P u := by
  have t := uses (A:=A) R a.graphs a.shared
  obtain ⟨i,p,o,k⟩ := ar.fixed
  refine ⟨fun x l => ⟨p,fun z => (t z _).mpr (v.pair x l z)⟩,?_,
    fun l => ⟨i,fun z => (t z _).mpr (v.ind l z)⟩,v.matrix⟩
  intro z m x l r y
  obtain ⟨laws,atoms⟩ := v.raw z m x l r y
  exact ⟨ar.core,o,k,laws,(t z _).mpr atoms⟩

include one

theorem decoder (Q : DiagramFor J R A h d) : ∃ T, Decoder R Q.d T Q.I := by
  obtain ⟨T,e⟩ := Q.project
  exact ⟨T,R5TranslateSymbols.decodeFor J R A one
    (R5TranslateSymbols.compatible R J (R5TranslateSymbols.faithful R) a.shared) Q e⟩

theorem matrix {u : N L} (m : Matrix R (Y R u) (Body R u))
    (z : N L) (p : Form) (used : Used J R A h d z p) (e : Body R u = p.code.eval R z) :
    MatrixRead J Q (Y R u) (Body R u) := by
  obtain ⟨_,D⟩ := decoder a one Q
  exact supported D (tags A a.graphs a.shared R) m z p
    ((uses R a.graphs a.shared z p).mpr used) e

theorem actual (m : i < R.S (top R h)) (yes : Run R (leafTest pr_number) (slot R h i))
    (ar : Arithmetic R) (v : Local J R A h d Q (slot R h i)) (g : Q.I (stmt R h i) n.val σ f) :
    Certificate J Q P (slot R h i) ∧ extra J Q P n.val f ∧ Parse.Well (inL V) f n.val ∧
      TrueLine (inL V) F.c F.d F.t J.v n.val f ∧ ValidAt J (extra J Q P) := by
  obtain ⟨_,D⟩ := decoder a one Q
  have t := tags A a.graphs a.shared R
  have c := extract (((R5TranslateProgram.checks R h).mp a.accepted).2.2 i m |>.mp yes) (needs a ar v)
  exact ⟨c,⟨_,σ,c,g⟩,D.well g,sound D t c g,valid D t P⟩

/-- 这里只保留没有命题表、等词自反或 number 证书的行。 -/
def Rest (J : F.Context G) (R : RawModel (E L)) (A : AtomRule (inL V)) (h d : N L)
    (Q : DiagramFor J R A h d) := ∃ e, ValidAt J e ∧
  ∀ i, i < R.S (top R h) → OpenLeaf R h i → ¬Certificate J Q P (slot R h i) →
    ∀ (n : N L) σ f, budget R (R5TranslateRows.cap R h (width J R)) (rank R i 2) n → I J Q (stmt R h i) n.val σ f →
      PropAx (inL V) n.val f ∨ J.Leaf n.val f ∨ e n.val f

theorem remaining (r : Rest J R A h d Q) : OtherLeaves J Q h := by
  obtain ⟨e,v,w⟩ := r
  obtain ⟨_,D⟩ := decoder a one Q
  refine ⟨fun n f => extra J Q P n f ∨ e n f,?_,?_⟩
  · rintro n f (u|u) wf
    · exact valid D (tags A a.graphs a.shared R) P n f u wf
    exact v n f u wf
  intro i m k n σ f l g
  by_cases c : Certificate J Q P (slot R h i)
  · exact .inr (.inr (.inl ⟨_,σ,c,g.2⟩))
  exact (w i m k c n σ f l g).imp_right (fun p => p.imp_right Or.inr)

/- `Local` 对所有剩余的算术行成立时，`Rest` 只需另两类叶。 -/
omit one in
theorem rest (ar : Arithmetic R)
    (localData : ∀ i, i < R.S (top R h) → OpenLeaf R h i → Number R (slot R h i) →
      Local J R A h d Q (slot R h i)) {e : Obj V → Obj V → Prop} (val : ValidAt J e)
    (other : ∀ i, i < R.S (top R h) → OpenLeaf R h i → Other R (slot R h i) →
      ∀ (n : N L) σ f, budget R (R5TranslateRows.cap R h (width J R)) (rank R i 2) n → I J Q (stmt R h i) n.val σ f →
        PropAx (inL V) n.val f ∨ J.Leaf n.val f ∨ e n.val f) : Rest J R A h d Q := by
  refine ⟨e,val,fun i m k nc => other i m k ?_⟩
  exact k.2.2.resolve_left (fun t => nc (extract t (needs a ar (localData i m k t))))

theorem placed (r : Rest J R A h d Q) :
    ∃ e, R5TranslateRows.Axioms R h (R5TranslateRows.cap R h (width J R)) (I J Q)
      (fun n f => J.Leaf n f ∨ e n f) ∧ ValidAt J e := by
  have t := ((R5TranslateProgram.checks R h).mp a.accepted).2.2
  have c := R5TranslateSymbols.compatible R J (R5TranslateSymbols.faithful R) a.shared
  exact (R5TranslateProgram.leaves_iff J Q t (R5TranslateSymbols.oneFor J R A one c)).mpr
    (remaining a one r)

omit a one

def Residual := ∀ {X : Type} [Nonempty X] {Y : Relation X} {M : Layer Y}
    {F' : R5UpperTruth.Frame M} {G' : M.M} (K : F'.Context G')
    [LinearOrder (N M)] [_root_.Zero (N M)] (r : RawModel (E M)) (j : N M) (b : Bool) (k : N M),
    Data K r program j b k → ∃ A : AtomRule (inL Y), Single A ∧ Supplies A K.n M ∧
    ∀ W : DiagramFor K r A j k, Shifts r j (I K W) ∧ Rest K r A j k W

theorem reduce (r : Residual) : R5TranslateProgram.Residual := by
  intro _ _ _ _ _ _ K _ _ x j l k data
  obtain ⟨A,m,u,t⟩ := r K x j l k data
  exact ⟨A,m,u,fun W => ⟨(t W).1,remaining data m (t W).2⟩⟩

theorem upper (r : Residual) (p : R5AdmissibleDomain.PerSeed) :
    R5AdmissibleDomain.B p.globalWO < Bare.pto R5UpperEnumeration.UNamed :=
  R5TranslateProgram.checked_upper (reduce r) p

end
end R5TranslateNumber
