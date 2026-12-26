import R5TranslateNumber
import R5TranslateProgramUnified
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
open R5TranslateImp (prog)
open R5TranslateShifts (Templates)

variable {u : N L} (a : Data J R program h b d) (one : Single A)

def Known (J : F.Context G) (R : RawModel (E L)) (A : AtomRule (inL V)) (h d : N L) (k : ℕ) :=
  Agrees R P k ∧ Outside R J A d (R.right (R.right h)) (num R k)

include a

theorem known {k : ℕ} (t : Known J R A h d k) :
    Form.Atom R J (ruleFor J R A d (R.right (R.right h))) P (num R k) :=
  (route A a.graphs a.shared R _).mpr t.2

theorem induction_at (l : Linked R (T.eval R T.inductionSchema (R.right u)) (R.left u))
    (lt : Known J R A h d lessIndex) : Certificate J Q P u := by
  apply Certificate.ind _ l
  have m := lt.1
  unfold Agrees at m
  refine ⟨?_,fun z => ?_⟩
  · simp only [Form.Matches,inductionOn,Formula.allSet,Formula.all,Formula.imp,m,true_and]
  have e : Form.Atom R J _ P _ := known a lt
  simp only [Form.fixed,Form.some,Form.Uses,inductionOn,Formula.allSet,Formula.all,
    Formula.imp,T.eval,e,true_and]

theorem pair_at (x : X R u = R.zero)
    (l : Linked R (T.eval R (T.fixed (liftF PA.axiomPair)) (X R u)) (R.left u))
    (lt : Known J R A h d lessIndex) (add : Known J R A h d (Raw.runIndex PA.add))
    (mul : Known J R A h d (Raw.runIndex PA.mul)) : Certificate J Q P u := by
  apply Certificate.zero x _ l
  have m := lt.1
  have j := add.1
  have k := mul.1
  have p := R5TranslateSymbols.faithful R Raw.fstIndex (.inl rfl)
  have q := R5TranslateSymbols.faithful R Raw.sndIndex (.inr (.inl rfl))
  unfold Agrees at m j k
  unfold Raw.fstIndex at p
  unfold Raw.sndIndex at q
  refine ⟨?_,fun z => ?_⟩
  · simp only [Form.Matches,PA.axiomPair,RawSyntax.pair,RawSyntax.call,RawSyntax.run,RawSyntax.lt,
      Transfer.all',Transfer.arr,liftF,m,j,k,p,q,true_and]
  have r : Form.Atom R J (ruleFor J R A d (R.right (R.right h))) P (num R (Raw.runIndex .left)) := program_name A a.graphs a.shared R 2
  have s : Form.Atom R J (ruleFor J R A d (R.right (R.right h))) P (num R (Raw.runIndex .right)) := program_name A a.graphs a.shared R 3
  have t : Form.Atom R J (ruleFor J R A d (R.right (R.right h))) P _ := known a lt
  have y : Form.Atom R J (ruleFor J R A d (R.right (R.right h))) P _ := known a add
  have v : Form.Atom R J (ruleFor J R A d (R.right (R.right h))) P _ := known a mul
  simp only [Form.fixed,Form.some,Form.Uses,PA.axiomPair,RawSyntax.pair,RawSyntax.run,
    RawSyntax.lt,RawSyntax.call,Transfer.all',Transfer.arr,liftF,T.eval,r,s,t,y,v,true_and]

include one

theorem comp_at (m : Matrix R (Y R u) (Body R u))
    (l : Linked R (T.eval R T.compSchema (R.right u)) (R.left u)) (z : N L) (p : Form)
    (used : Used J R A h d z p) (e : Body R u = p.code.eval R z) : Certificate J Q P u :=
  .comp m (matrix a one m z p used e) l

/-- 受检的单个等词、隶属、目录内关系矩阵。实参是任意内部变量号。 -/
theorem simple (m : Matrix R (Y R u) (Body R u))
    (l : Linked R (T.eval R T.compSchema (R.right u)) (R.left u)) (x y : N L)
    (e : Body R u = Eqn R x y ∨ Body R u = member R x y ∨
      ∃ i, Body R u = Rel R (prog R d (R.right (R.right h)) i) x y) : Certificate J Q P u := by
  rcases e with e|e|⟨i,e⟩
  · apply comp_at a one m l (R.pair x y) (.eqn T.arg.fst T.arg.snd) trivial
    simpa only [Eqn,Form.code,T.eqn,T.eval,R.left_pair,R.right_pair] using e
  · apply comp_at a one m l (R.pair x y) (.mem T.arg.fst T.arg.snd) trivial
    simpa only [member,Form.code,T.mem,T.eval,R.left_pair,R.right_pair] using e
  let k := prog R d (R.right (R.right h)) i
  apply comp_at a one m l (R.pair k (R.pair x y)) (.flex T.arg.fst T.arg.snd.fst T.arg.snd.snd)
  · intro off
    exact (off i (R.left_pair _ _)).elim
  simpa only [k,R5TranslateVerified.Rel,Form.code,T.eval,R.left_pair,R.right_pair] using e

theorem deliver (c : Certificate J Q P u) (i : Q.I (R.left u) n.val σ f) :
    extra J Q P n.val f ∧ Parse.Well (inL V) f n.val ∧
    TrueLine (inL V) F.c F.d F.t J.v n.val f ∧ ValidAt J (extra J Q P) := by
  obtain ⟨_,D⟩ := decoder a one Q
  have t := tags A a.graphs a.shared R
  exact ⟨⟨_,_,c,i⟩,D.well i,sound D t c i,valid D t P⟩

omit a one

def TemplatesLeft := ∀ {X : Type} [Nonempty X] {Y : Relation X} {M : Layer Y}
    {F' : R5UpperTruth.Frame M} {G' : M.M} (K : F'.Context G')
    [LinearOrder (N M)] [_root_.Zero (N M)] (r : RawModel (E M)) (j : N M) (b : Bool) (k : N M),
    Data K r program j b k → ∃ A : AtomRule (inL Y), Single A ∧ Supplies A K.n M ∧ Templates A K.n ∧
    ∀ W : DiagramFor K r A j k, Rest K r A j k W

theorem templates (s : TemplatesLeft) : R5TranslateProgram.TemplateLeaves := by
  intro _ _ _ _ _ _ K _ _ r j l k v
  obtain ⟨D,m,u,t,g⟩ := s K r j l k v
  exact ⟨D,m,u,t,fun W => remaining v m (g W)⟩

theorem combined (s : TemplatesLeft) : R5AdmissibleRoot.Internal (Machine.implementation program) ∧
    ∀ p : R5AdmissibleDomain.PerSeed,
      R5AdmissibleDomain.B p.globalWO < Bare.pto Syntax.D₁Named ∧
      R5AdmissibleDomain.B p.globalWO < Bare.pto R5UpperEnumeration.UNamed :=
  (R5TranslateProgram.combined (templates s)).2

end
end R5TranslateNumber
