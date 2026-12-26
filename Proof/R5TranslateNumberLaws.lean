import R5TranslateNumberSchema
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

variable (P : Machine.Parts checker) (F) (z : N L) (ρ : Env L)

theorem run_graph (a : T) (x y : N L) :
    R5TranslateImp.runs (Fuel P) ((T.graph a).eval R z) x y ↔ graph R P (a.eval R z) x y := Iff.rfl

theorem run_less (a : Core R P) (x y : N L) :
    R5TranslateImp.runs (Fuel P) (num R lessIndex) x y ↔ x < y := by
  have e := a.less
  unfold Agrees at e
  rw [e,R.less]

namespace Form
variable {R P} (a : Core R P) (c d : T)
include a

theorem base_true (l : Laws R P (c.eval R z) (d.eval R z)) : eval R P z F (base c) ρ := by
  simp (disch:=decide) only [base,eq,run,atPair,RawSyntax.pair,RawSyntax.run,liftF,fixed,eval,all_iff,some_iff,arr_iff,
    T.eval,push,(digits R).eq_iff,run_num,run_graph,true_and,if_neg,↓reduceIte,Subtype.val_inj,←show Raw.fstIndex = Raw.runIndex .left from rfl,←show Raw.sndIndex = Raw.runIndex .right from rfl,a.pair]
  exact ⟨l.unique,l.total,fun x y t w h g => ((a.zero x y).mp h).trans ((a.zero t w).mp g).symm,
    fun _ _ => ⟨_,rfl⟩,fun _ _ _ _ h g => h.trans g.symm⟩

theorem test_true (l : Laws R P (c.eval R z) (d.eval R z)) : eval R P z F (test c) ρ := by
  simp (disch:=decide) only [test,call,run,atPair,RawSyntax.pair,RawSyntax.run,liftF,fixed,eval,
    all_iff,some_iff,both_iff,T.eval,push,(digits R).eq_iff,run_num,run_graph,true_and,if_neg,↓reduceIte,
    ←show Raw.fstIndex = Raw.runIndex .left from rfl,←show Raw.sndIndex = Raw.runIndex .right from rfl,
    a.pair,a.zero,a.succ,exists_eq_left]
  exact l.test

theorem combine_true (l : Laws R P (c.eval R z) (d.eval R z)) : eval R P z F (combine c d) ρ := by
  simp (disch:=decide) only [combine,run,atPair,RawSyntax.pair,RawSyntax.run,liftF,fixed,eval,
    all_iff,some_iff,both_iff,T.eval,push,(digits R).eq_iff,run_num,run_graph,true_and,if_neg,↓reduceIte,
    ←show Raw.fstIndex = Raw.runIndex .left from rfl,←show Raw.sndIndex = Raw.runIndex .right from rfl,
    a.pair,eval_join,eval_comp]
  exact ⟨l.pair,l.compose⟩

theorem recursion_true (l : Laws R P (c.eval R z) (d.eval R z)) : eval R P z F (recursion c d) ρ := by
  simp (disch:=decide) only [recursion,triple,call,run,atPair,RawSyntax.pair,RawSyntax.run,liftF,fixed,eval,
    all_iff,some_iff,both_iff,T.eval,push,(digits R).eq_iff,run_num,run_graph,true_and,if_neg,↓reduceIte,
    ←show Raw.fstIndex = Raw.runIndex .left from rfl,←show Raw.sndIndex = Raw.runIndex .right from rfl,
    a.pair,a.zero,a.succ,exists_eq_left,eval_recu]
  exact ⟨l.start,l.step⟩

theorem minimum_true (l : Laws R P (c.eval R z) (d.eval R z)) : eval R P z F (minimum c) ρ := by
  simp (disch:=decide) only [minimum,lt,eq,call,run,atPair,RawSyntax.pair,RawSyntax.run,RawSyntax.lt,
    liftF,fixed,eval,all_iff,some_iff,both_iff,arr_iff,T.eval,push,(digits R).eq_iff,run_num,run_graph,
    true_and,if_neg,↓reduceIte,Subtype.val_inj,
    ←show Raw.fstIndex = Raw.runIndex .left from rfl,←show Raw.sndIndex = Raw.runIndex .right from rfl,
    a.pair,a.zero,exists_eq_left,eval_search,run_less R P a]
  exact l.minimum

theorem sentence_true (o : Matches R P (liftF RawSyntax.order)) (k : Matches R P (liftF RawSyntax.coding))
    (l : Laws R P (R.left z) (R.right z)) : eval R P z F sentence ρ := by
  unfold sentence
  refine ⟨(every_iff R F P z ρ _ _ _).mpr (fun _ _ => rfl),
    base_true F z ρ a T.arg.fst T.arg.snd l,
    fixed_true R P z F o order_closed order_coding.1 ρ,
    fixed_true R P z F k coding_closed order_coding.2 ρ,
    test_true F z ρ a T.arg.fst T.arg.snd l,combine_true F z ρ a T.arg.fst T.arg.snd l,
    recursion_true F z ρ a T.arg.fst T.arg.snd l,minimum_true F z ρ a T.arg.fst T.arg.snd l⟩
end Form

variable {R J P F z} {A : AtomRule (inL V)} {Q : Diagram R A} {Y : Obj V}
  {q n : N L} {σ : Env L} {f : Obj V}

/-- 一个内部程序对，不量化其余程序对。 -/
structure RawCase (R : RawModel (E L)) (J : F.Context G) (P : Machine.Parts checker)
    (A : AtomRule (inL V)) (z : N L) : Prop where
  core : Core R P
  order : Form.Matches R P (liftF RawSyntax.order)
  coding : Form.Matches R P (liftF RawSyntax.coding)
  laws : Laws R P (R.left z) (R.right z)
  atoms : Form.sentence.Uses R z (Form.Atom R J A P)

theorem raw_line (D : Decoder R Q.d Y Q.I) (tags : Tags R J A) (r : RawCase R J P A z)
    (link : Linked R (T.eval R T.sentence z) q) (i : Q.I q n.val σ f) :
    R5AdmissibleSemantics.TrueLine (inL V) F.c F.d F.t J.v n.val f := by
  rw [← Form.sentence_code] at link
  exact closed D (Form.read D tags _ r.atoms)
    (fun t => Form.sentence_true F z t r.core r.order r.coding r.laws) link i
end
end R5TranslateNumber
