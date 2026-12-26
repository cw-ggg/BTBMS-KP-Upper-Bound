import R5TranslateFixedActual

/-! 燃料接合的两种强度。安装原燃料逐 t 不变，复核只在已知五号正确时保证停机语义不变。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5TranslateFixed
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation
open R5TranslateImp (runs)
open R5TranslateNumber (Laws Fuel Form runAt)
open R5UpperChecker (checker)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)} {C : Machine.Parts checker}

theorem Spec.runs (a : Spec R C) (i : N L) :
    R5TranslateImp.runs (Fuel (adjust C)) i = R5TranslateImp.runs (Fuel C) i := (stable R C).mpr a.five i

theorem Spec.laws (a : Spec R C) (c d : N L) : Laws R (adjust C) c d ↔ Laws R C c d := by
  have g (k : N L) : R5TranslateNumber.graph R (adjust C) k = R5TranslateNumber.graph R C k := a.runs _
  constructor <;> rintro ⟨u,t,y,p,j,m,r,s⟩ <;> constructor <;> simp only [g,a.runs] at * <;> assumption

theorem Spec.eval (a : Spec R C) (F : R5UpperTruth.Frame L) (z : N L) (p : R5TranslateNumber.Form) (σ : Env L) :
    p.eval R (adjust C) z F σ ↔ p.eval R C z F σ := by
  induction p generalizing σ with
  | eqn | mem => rfl
  | rel | flex => simp only [R5TranslateNumber.Form.eval,runAt,a.runs]
  | nt p ih => exact not_congr (ih σ)
  | con p q ih jh => exact and_congr (ih σ) (jh σ)
  | ex s x p ih => exact exists_congr fun _ => and_congr_right fun _ => ih _

theorem Spec.edges (a : Spec R C) (h x y : N L) :
    (∃ t, Record L (adjust C) h x y t) ↔ ∃ t, Record L C h x y t := by
  have dom (d x : N L) : R5UpperTruth.Dom (Fuel (adjust C)) d x ↔ R5UpperTruth.Dom (Fuel C) d x :=
    or_congr_right $ exists_congr fun i => and_congr_right fun _ =>
      show R5TranslateImp.runs (Fuel (adjust C)) i x x ↔ R5TranslateImp.runs (Fuel C) i x x by rw [a.runs]
  refine (R5UpperTruth.edge_iff (Fuel (adjust C)) h x y).symm.trans (Iff.trans ?_
    (R5UpperTruth.edge_iff (Fuel C) h x y))
  exact and_congr (dom _ _) (and_congr (dom _ _) (show
    R5TranslateImp.runs (Fuel (adjust C)) ((K L).right ((K L).right h)) x y ↔
    R5TranslateImp.runs (Fuel C) ((K L).right ((K L).right h)) x y by rw [a.runs]))

theorem installed_laws (R : RawModel (E L)) (C : Machine.Parts checker) (c d : N L) :
    Laws R (install C) c d ↔ Laws R C c d := by
  constructor <;> rintro ⟨u,t,y,p,j,m,r,s⟩ <;> exact ⟨u,t,y,p,j,m,r,s⟩

theorem installed_eval (R : RawModel (E L)) (C : Machine.Parts checker)
    (F : R5UpperTruth.Frame L) (z : N L) (p : R5TranslateNumber.Form) (σ : Env L) :
    p.eval R (install C) z F σ ↔ p.eval R C z F σ := by
  induction p generalizing σ with
  | eqn | mem | rel | flex => rfl
  | nt p ih => exact not_congr (ih σ)
  | con p q ih jh => exact and_congr (ih σ) (jh σ)
  | ex s x p ih => exact exists_congr fun _ => and_congr_right fun _ => ih _
end
end R5TranslateFixed
