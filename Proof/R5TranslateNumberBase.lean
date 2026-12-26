import R5TranslateNumberFixed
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
open Form (Closed Matches fixed)

variable (P : Machine.Parts checker)

theorem ind_closed : Closed (inductionOn lessIndex) := by
  intro s i
  cases s <;> simp [inductionOn,Formula.allSet,Formula.all,Formula.imp,Formula.free]; tauto

theorem pair_closed : Closed (liftF PA.axiomPair) := by
  intro s i
  cases s <;> simp [PA.axiomPair,RawSyntax.pair,RawSyntax.run,RawSyntax.call,RawSyntax.lt,
    Transfer.all',Transfer.arr,Formula.free,liftF]; tauto

theorem order_closed : Closed (liftF RawSyntax.order) := by
  intro s i
  cases s <;> simp [RawSyntax.order,RawSyntax.run,RawSyntax.lt,Transfer.all',Transfer.arr,
    Transfer.alt,Transfer.iff',Formula.free,liftF]; tauto

theorem coding_closed : Closed (liftF RawSyntax.coding) := by
  intro s i
  cases s <;> simp [RawSyntax.coding,RawSyntax.pair,RawSyntax.run,RawSyntax.call,RawSyntax.lt,
    Transfer.all',Transfer.arr,Formula.free,liftF]; tauto

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
theorem order_coding : Valid (E L) (Reals L.source) (liftF RawSyntax.order) ∧
    Valid (E L) (Reals L.source) (liftF RawSyntax.coding) := by
  have t := (Bare.Reglue.arithmetic L.original).base _ (.number (pa_extends (raw_sentence .zero .zero)))
  exact ⟨fun ρ η h => (t ρ η h).2.2.1,fun ρ η h => (t ρ η h).2.2.2.1⟩

variable {A : AtomRule (inL V)} {Q : Diagram R A} {Y : Obj V} {p q n : N L} {σ : Env L} {f : Obj V}

structure Fixed (A : AtomRule (inL V)) (p : Formula) : Prop where
  agrees : Matches R P p
  atoms : ∀ z, (fixed p).Uses R z (Form.Atom R J A P)

variable {R J P} (D : Decoder R Q.d Y Q.I) (tags : Tags R J A)
include D tags

theorem fixed_line {b : Formula} (s : Fixed R J P A b) (v : Valid (E L) (Reals L.source) b)
    (c : Closed b) (z : N L) (link : Linked R (T.eval R (T.fixed b) z) q) (i : Q.I q n.val σ f) :
    R5AdmissibleSemantics.TrueLine (inL V) F.c F.d F.t J.v n.val f := by
  rw [← Form.fixed_code] at link
  exact closed D (Form.read D tags _ (s.atoms z)) (Form.fixed_true R P z F s.agrees c v) link i

theorem induction (s : Fixed R J P A (inductionOn lessIndex)) (z : N L)
    (link : Linked R (T.eval R T.inductionSchema z) q) (i : Q.I q n.val σ f) :
    R5AdmissibleSemantics.TrueLine (inL V) F.c F.d F.t J.v n.val f :=
  fixed_line D tags s ((Bare.Reglue.arithmetic L.original).base _ .induction) ind_closed z link i

theorem pair (s : Fixed R J P A (liftF PA.axiomPair)) (z : N L)
    (link : Linked R (T.eval R (T.fixed (liftF PA.axiomPair)) z) q) (i : Q.I q n.val σ f) :
    R5AdmissibleSemantics.TrueLine (inL V) F.c F.d F.t J.v n.val f :=
  fixed_line D tags s ((Bare.Reglue.arithmetic L.original).base _ (.number (.inr rfl))) pair_closed z link i

end
end R5TranslateNumber
