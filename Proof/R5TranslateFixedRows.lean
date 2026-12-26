import R5TranslateFixedRoute

/-! 任意符合固定号规格的燃料，语义与实际读值使用同一张图。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TranslateFixed
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef Parse Truth
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation R5AdmissibleSemantics
open R5TranslateImp
open R5TranslateSymbols (ruleFor Compatible)
open R5TranslateAtoms (ceiling basics Within)
open R5TranslateRows (add plus_step plus_zero)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)
    [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L))
open R5TranslatePool (entries)
open R5TranslateProgram (Data DiagramFor OpenLeaf I)
open R5TranslateVerified (T Linked Number Plain Matrix)
open R5TranslateNumber (Form Tags Fuel Laws MatrixRead Other Needs Certificate extra)
open R5TranslateLeaves (X Y Body)
open R5TranslateRows (Axioms ValidAt budget rank cap width children)
open OneY.PairPTO.ACA.Second

variable {R J} {r : Obj V} {b h d i z x : N L} {C : Machine.Parts R5UpperChecker.checker}
    {A : R5TranslatePool.AtomRule (inL V)}

def Covered (J : F.Context G) (R : RawModel (E L)) (C : Machine.Parts R5UpperChecker.checker)
    (A : R5TranslatePool.AtomRule (inL V)) (b : N L) :=
  ∀ k, k<b → Form.Atom R J A C k

theorem Covered.fixed (a : Covered J R C A b) (p : Formula) (l : num R (ceiling p)<b) :
    (Form.fixed p).Uses R z (Form.Atom R J A C) := by
  induction p with
  | eq | mem => exact trivial
  | rel k _ _ => exact a _ l
  | neg _ ih | ex _ _ ih | exSet _ _ ih => exact ih l
  | and p q ih jh =>
    exact ⟨ih (((R5TranslateRows.num_lt R).monotone (le_max_left _ _)).trans_lt l),
      jh (((R5TranslateRows.num_lt R).monotone (le_max_right _ _)).trans_lt l)⟩

theorem Covered.uses (a : Covered J R C A b) (p : R5TranslateNumber.Form) (s : Syntax R x (p.code.eval R z))
    (l : ∀t, t≤p.code.eval R z → R.left (R.right t)<b) : p.Uses R z (Form.Atom R J A C) := by
  induction p with
  | eqn | mem => exact trivial
  | rel k u v =>
    have m := l _ le_rfl
    simp only [Form.code,T.rel,T.eval,R.left_pair,R.right_pair] at m
    exact @a _ m
  | flex k u v =>
    have m := l _ le_rfl
    simp only [Form.code,T.eval,R.left_pair,R.right_pair] at m
    exact @a _ m
  | nt p ih =>
    change Syntax R x (neg R (p.code.eval R z)) at s
    have c := (children s).1 (R.left_pair _ _)
    rw [neg,R.right_pair] at c
    exact ih (s.child R c) fun _ m => l _ (m.trans c.1.le)
  | con p q ih jh =>
    change Syntax R x (R5TranslateVerified.Con R (p.code.eval R z) (q.code.eval R z)) at s
    have c := (children s).2.1 (R.left_pair _ _)
    simp only [R5TranslateVerified.Con,R.left_pair,R.right_pair] at c
    exact ⟨ih (s.child R c.1) (fun _ m => l _ (m.trans c.1.1.le)),
      jh (s.child R c.2) (fun _ m => l _ (m.trans c.2.1.le))⟩
  | ex t y p ih =>
    cases t
    · change Syntax R x (ex R 5 (y.eval R z) (p.code.eval R z)) at s
      have c := (children s).2.2 (.inl (R.left_pair _ _))
      simp only [ex,R.right_pair] at c
      exact ih (s.child R c) fun _ m => l _ (m.trans c.1.le)
    change Syntax R x (ex R 6 (y.eval R z) (p.code.eval R z)) at s
    have c := (children s).2.2 (.inr (R.left_pair _ _))
    simp only [ex,R.right_pair] at c
    exact ih (s.child R c) fun _ m => l _ (m.trans c.1.le)

variable {Q : R5TranslatePool.Diagram R A} {T' : Obj V}

/-- 不含原子读值假设。动态定律只对真实 `Linked` 行所需的程序对要求。 -/
structure MathAt (J : F.Context G) (R : RawModel (E L)) (C : Machine.Parts R5UpperChecker.checker)
    (Q : R5TranslatePool.Diagram R A) (u : N L) : Prop where
  raw : ∀ z, z < X R u → X R u = R.S z → Plain R (R.left z) → Plain R (R.right z) →
    Linked R (T.eval R T.sentence z) (R.left u) → Laws R C (R.left z) (R.right z)
  matrix : Matrix R (Y R u) (Body R u) → Linked R (T.eval R T.compSchema (R.right u)) (R.left u) →
    MatrixRead J Q (Y R u) (Body R u) ∨ ∃ (z : N L) (p : R5TranslateNumber.Form), Body R u=p.code.eval R z

structure View (J : F.Context G) (R : RawModel (E L)) (C : Machine.Parts R5UpperChecker.checker)
    (h b : N L) (Q : R5TranslatePool.Diagram R A) (T' : Obj V) : Prop where
  spec : Spec R C
  within : Within R h b
  basic : num R basics < b
  covered : Covered J R C A b
  tags : Tags R J A
  decode : R5TranslateRows.Decoder R Q.d T' Q.I
  single : R5TranslatePool.Single A
  tests : R5TranslateVerified.Tests R h

variable (v : View J R C h b Q T')
include v

variable {u n : N L} {σ : Env L} {f : Obj V}

theorem View.pair (x : X R u = R.zero)
    (l : Linked R (T.eval R (T.fixed (liftF PA.axiomPair)) (X R u)) (R.left u)) : Certificate J Q C u :=
  .zero x ⟨v.spec.fixed.2.1,fun _ => v.covered.fixed _
    (((R5TranslateRows.num_lt R).monotone (le_max_left _ _)).trans_lt v.basic)⟩ l

theorem View.ind (l : Linked R (T.eval R T.inductionSchema (R.right u)) (R.left u)) : Certificate J Q C u :=
  .ind ⟨v.spec.fixed.1,fun _ => v.covered.fixed _
    (((R5TranslateRows.num_lt R).monotone (le_max_right _ _)).trans_lt v.basic)⟩ l

theorem View.raw (l : i<R.S (top R h)) (lt : z < X R (slot R h i))
    (x : X R (slot R h i) = R.S z) (j : Plain R (R.left z)) (w : Plain R (R.right z))
    (q : Linked R (T.eval R T.sentence z) (stmt R h i)) (laws : Laws R C (R.left z) (R.right z)) :
    Certificate J Q C (slot R h i) := by
  refine .succ z lt x j w ⟨v.spec.core,v.spec.fixed.2.2.1,v.spec.fixed.2.2.2,laws,
    v.covered.uses (x:=R.zero) _ ?_ ?_⟩ q
  · rw [Form.sentence_code]; exact q.2.1
  rw [Form.sentence_code]
  exact v.within i l _ (.inr (.inr (.inr (.inr (.inr ⟨z,lt,rfl⟩)))))

theorem View.matrix (l : i<R.S (top R h)) (m : Matrix R (Y R (slot R h i)) (Body R (slot R h i)))
    (z : N L) (p : R5TranslateNumber.Form) (e : Body R (slot R h i) = p.code.eval R z) :
    MatrixRead J Q (Y R (slot R h i)) (Body R (slot R h i)) := by
  refine R5TranslateNumber.supported v.decode v.tags m z p (v.covered.uses (x:=Y R (slot R h i)) p ?_ ?_) e
  · rw [← e]; exact m.2.2.1
  rw [← e]
  exact v.within i l _ (.inr (.inr (.inr (.inr (.inl rfl)))))

/-- 包括任意内部程序号与任意两个内部变量号。 -/
theorem View.relation (l : i<R.S (top R h)) (m : Matrix R (Y R (slot R h i)) (Body R (slot R h i)))
    (q : Linked R (T.eval R T.compSchema (R.right (slot R h i))) (stmt R h i)) (k x y : N L)
    (e : Body R (slot R h i) = R5TranslateVerified.Rel R k x y) : Certificate J Q C (slot R h i) := by
  refine .comp m (v.matrix l m (R.pair k (R.pair x y)) (.flex T.arg.fst T.arg.snd.fst T.arg.snd.snd) ?_) q
  simpa only [R5TranslateVerified.Rel,Form.code,T.eval,R.left_pair,R.right_pair] using e

theorem View.deliver (c : Certificate J Q C u) (a : I J Q (R.left u) n.val σ f) :
    extra J Q C n.val f ∧ Parse.Well (inL V) f n.val ∧
    TrueLine (inL V) F.c F.d F.t J.v n.val f ∧ ValidAt J (extra J Q C) :=
  ⟨⟨_,_,c,a.2⟩,v.decode.well a.2,R5TranslateNumber.sound v.decode v.tags c a.2,
    R5TranslateNumber.valid v.decode v.tags C⟩

theorem View.needs (l : i<R.S (top R h)) (m : MathAt J R C Q (slot R h i)) :
    Needs J Q C (slot R h i) := by
  have low := (R5TranslateRows.num_lt R).monotone
  obtain ⟨ind,pa,o,k⟩ := v.spec.fixed
  refine ⟨fun _ _ => ⟨pa, fun _ => v.covered.fixed _ ((low (le_max_left _ _)).trans_lt v.basic)⟩,?_,
    fun _ => ⟨ind, fun _ => v.covered.fixed _ ((low (le_max_right _ _)).trans_lt v.basic)⟩,?_⟩
  · intro z lt x j w q
    refine ⟨v.spec.core,o,k,m.raw z lt x j w q,v.covered.uses (x:=R.zero) _ ?_ ?_⟩
    · rw [Form.sentence_code]; exact q.2.1
    rw [Form.sentence_code]
    exact v.within i l _ (.inr (.inr (.inr (.inr (.inr ⟨z,lt,rfl⟩)))))
  intro t w
  rcases m.matrix t w with a|⟨z,p,e⟩
  · exact a
  exact v.matrix l t z p e

theorem View.actual (l : i<R.S (top R h)) (yes : Run R (leafTest R5UpperChecker.pr_number) (slot R h i))
    (m : MathAt J R C Q (slot R h i)) {n : N L} {σ : Env L} {f : Obj V}
    (u : I J Q (stmt R h i) n.val σ f) : Certificate J Q C (slot R h i) ∧
    TrueLine (inL V) F.c F.d F.t J.v n.val f := by
  have c := R5TranslateNumber.extract ((v.tests i l).mp yes) (v.needs l m)
  exact ⟨c,R5TranslateNumber.sound v.decode v.tags c u.2⟩

omit v
/-- 只在非表、非自反且没有数值分支的行上要求其余叶。 -/
structure Remaining (J : F.Context G) (R : RawModel (E L)) (C : Machine.Parts R5UpperChecker.checker)
    (h : N L) (Q : R5TranslatePool.Diagram R A) : Prop where
  number : ∀i, i < R.S (top R h) → OpenLeaf R h i → Number R (slot R h i) →
    MathAt J R C Q (slot R h i)
  other : ∃e, ValidAt J e ∧ ∀ i, i < R.S (top R h) → OpenLeaf R h i → ¬Number R (slot R h i) →
    Other R (slot R h i) → ∀ (n : N L) σ f, budget R (R5TranslateRows.cap R h (width J R)) (rank R i 2) n →
    I J Q (stmt R h i) n.val σ f → PropAx (inL V) n.val f ∨ J.Leaf n.val f ∨ e n.val f

include v in
theorem View.leaves (a : Remaining J R C h Q) : R5TranslateProgram.LeavesAt J Q h := by
  apply (R5TranslateProgram.leaves_iff J Q v.tests v.single).mpr
  obtain ⟨e,u,y⟩ := a.other
  refine ⟨fun n f => extra J Q C n f ∨ e n f,?_,?_⟩
  · rintro n f (p|p) wf
    · exact R5TranslateNumber.valid v.decode v.tags C n f p wf
    exact u n f p wf
  intro i l o n σ f m x
  by_cases c : Number R (slot R h i)
  · exact .inr (.inr (.inl ⟨_,σ,R5TranslateNumber.extract c (v.needs l (a.number i l o c)),x.2⟩))
  exact (y i l o c (o.2.2.resolve_left c) n σ f m x).imp_right (fun z => z.imp_right Or.inr)
end
end R5TranslateFixed
