import R5TranslateNumberRoutes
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
open R5AdmissibleSemantics (TrueLine PropAx)
open R5TranslateRows (Axioms ValidAt budget rank)
open R5TranslateLeaves (X Y Body)
open R5UpperChecker (pr_number pr_logic pr_sorts)
variable {R J} {A : AtomRule (inL V)} (Q : Diagram R A) (P : Machine.Parts checker)
    {h i u n : N L} {σ : Env L} {f T' : Obj V}

/-- 可逐支交付。所有码、实参及叶证书均来自同一行。 -/
inductive Certificate (J : F.Context G) (Q : Diagram R A) (P : Machine.Parts checker)
    (u : N L) : Prop where
  | zero (x : X R u = R.zero) (s : Fixed R J P A (liftF PA.axiomPair))
      (l : Linked R (T.eval R (T.fixed (liftF PA.axiomPair)) (X R u)) (R.left u))
  | succ (z : N L) (below : z < X R u) (x : X R u = R.S z)
      (a : Plain R (R.left z)) (b : Plain R (R.right z)) (s : RawCase R J P A z)
      (l : Linked R (T.eval R T.sentence z) (R.left u))
  | ind (s : Fixed R J P A (inductionOn lessIndex))
      (l : Linked R (T.eval R T.inductionSchema (R.right u)) (R.left u))
  | comp (m : Matrix R (Y R u) (Body R u)) (s : MatrixRead J Q (Y R u) (Body R u))
      (l : Linked R (schema R (X R u) (Y R u) (Body R u)) (R.left u))

variable (J)

def extra (n f : Obj V) := ∃ u σ, Certificate J Q P u ∧ Q.I (R.left u) n σ f

variable {J Q P}

theorem sound (D : Decoder R Q.d T' Q.I) (tags : Tags R J A) (a : Certificate J Q P u)
    (i : Q.I (R.left u) n.val σ f) : TrueLine (inL V) F.c F.d F.t J.v n.val f := by
  cases a with
  | zero _ s l => exact pair D tags s _ l i
  | succ _ _ _ _ _ s l => exact raw_line D tags s l i
  | ind s l => exact induction D tags s _ l i
  | comp _ s l => obtain ⟨_,r,a⟩ := s; exact comp_line D tags r a l i

theorem valid (D : Decoder R Q.d T' Q.I) (tags : Tags R J A) (P : Machine.Parts checker) :
    ValidAt J (extra J Q P) := by
  rintro m f ⟨u,σ,c,g⟩ wf
  exact sound D tags c (n:=⟨m,wf.root.1 _ L.H.same_numbers.1⟩) g

/-- 只对本次行出现的分支索取条件。 -/
structure Needs (J : F.Context G) (Q : Diagram R A) (P : Machine.Parts checker) (u : N L) : Prop where
  pair : X R u = R.zero → Linked R (paProg.val R (X R u)) (R.left u) →
    Fixed R J P A (liftF PA.axiomPair)
  raw : ∀ z, z < X R u → X R u = R.S z → Plain R (R.left z) → Plain R (R.right z) →
    Linked R (T.eval R T.sentence z) (R.left u) → RawCase R J P A z
  ind : Linked R (T.eval R T.inductionSchema (R.right u)) (R.left u) →
    Fixed R J P A (inductionOn lessIndex)
  matrix : Matrix R (Y R u) (Body R u) → Linked R (T.eval R T.compSchema (R.right u)) (R.left u) →
    MatrixRead J Q (Y R u) (Body R u)

theorem extract (r : Number R u) (a : Needs J Q P u) : Certificate J Q P u := by
  rcases r with ⟨⟨h,e⟩|⟨z,m,h,e,k,w⟩,t⟩|t|⟨m,t⟩
  · exact .zero h (a.pair h t) (e ▸ t)
  · rw [e] at t
    exact .succ z m h k w (a.raw _ m h k w t) t
  · exact .ind (a.ind t) t
  exact .comp m (a.matrix m t) t


theorem checked (D : Decoder R Q.d T' Q.I) (tags : Tags R J A) (ok : Accepted L B h)
    (m : i < R.S (top R h)) (yes : Run R (leafTest pr_number) (slot R h i))
    (a : Needs J Q B (slot R h i)) (g : Q.I (stmt R h i) n.val σ f) :
    Row R h i (slot R h i) ∧ Certificate J Q B (slot R h i) ∧ extra J Q B n.val f ∧
    TrueLine (inL V) F.c F.d F.t J.v n.val f := by
  obtain ⟨row,t⟩ := line L R ok ((order L R _ _).mp m)
  have c := extract (t.mp yes) a
  exact ⟨row,c,⟨_,σ,c,g⟩,sound D tags c g⟩

/-- 把接受判据、逐燃料关系和实际图联系起来。`meet B C` 取左侧燃料。 -/
theorem joint (R : RawModel (E L)) (C : Machine.Parts checker)
    (ok : Accepted L (meet B C) h) (fuel : Fuel D = Fuel C)
    (eg : R5TranslateImp.Edges (meet B C) h G) :
    Check R h ∧ Tests R h ∧ Accepted L C h ∧ R5TranslateImp.Edges C h G := by
  obtain ⟨⟨c,t⟩,a⟩ := (joint_checks L C R h).mp ok
  exact ⟨c,t,a,fun x y => (eg x y).trans (exists_congr (joint_record L C fuel h x y))⟩

/-- 反向合取保留 C 自己的燃料，无需与 D 比较。 -/
theorem reversed (R : RawModel (E L)) (C : Machine.Parts checker)
    (ok : Accepted L (meet C B) h) (eg : R5TranslateImp.Edges (meet C B) h G) :
    Check R h ∧ Tests R h ∧ Accepted L C h ∧ R5TranslateImp.Edges C h G := by
  obtain ⟨a,b⟩ := (accepted_meet C B L h).mp ok
  obtain ⟨c,t⟩ := (accepted_B L R h).mp b
  exact ⟨c,t,a,eg⟩

def Other (R : RawModel (E L)) (u : N L) := Run R (leafTest pr_sorts) u ∨ Run R (leafTest pr_logic) u

/-- 任意程序实现 P，实际考察的行和预算固定。 -/
theorem axioms (D : Decoder R Q.d T' Q.I) (tags : Tags R J A)
    (P : Machine.Parts checker) (t : Tests R h) (C : N L)
    (cases : ∀ i, i < R.S (top R h) → Number R (slot R h i) → Needs J Q P (slot R h i))
    {I : Image L} (sub : ∀ {p n σ f}, I p n σ f → Q.I p n σ f)
    {e : Obj V → Obj V → Prop} (v : ValidAt J e)
    (other : ∀ i, i < R.S (top R h) → ¬Number R (slot R h i) → Other R (slot R h i) →
      ∀ (n : N L) σ f, budget R C (rank R i 2) n → I (stmt R h i) n.val σ f →
        PropAx (inL V) n.val f ∨ J.Leaf n.val f ∨ e n.val f) :
    let E := fun n f => extra J Q P n f ∨ e n f
    Axioms R h C I (fun n f => J.Leaf n f ∨ E n f) ∧ ValidAt J E := by
  constructor
  · intro i m l n σ f b g
    by_cases a : Number R (slot R h i)
    · exact .inr (.inr (.inl ⟨_,σ,extract a (cases i m a),sub g⟩))
    exact (other i m a (l.resolve_left fun y => a ((t i m).mp y)) n σ f b g).imp_right
      (fun k => k.imp_right Or.inr)
  rintro n f (a|b) wf
  · exact valid D tags P n f a wf
  exact v n f b wf

end
end R5TranslateNumber
