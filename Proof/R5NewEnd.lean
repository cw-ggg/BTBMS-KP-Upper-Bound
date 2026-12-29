import R5NewClockScene

/-! 原二阶语义下的末句。域程序和比较程序均可取模型内任意数。 -/
set_option autoImplicit false
namespace R5NewClock.Proof.End
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation OmegaY.PTO.Gap
open R5TranslateEnd (symbols template)
variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    {D : Basis M} [OrderedBasis D] {W : Scope D} (A : Frame W)
    {X : M.N → Prop} {flag : Bool} {d e : M.N}

/-- 末句恰好否定同一实数域中存在一张按原程序下降的函数图。 -/
theorem valid_iff :
    Second.Valid (fun k => reach R (symbols d e (num R Raw.fstIndex)
      (num R Raw.sndIndex) (num R Raw.succIndex) k)) (Arithmetic.Reals A.view) (template flag) ↔
    ¬ ∃ X, Arithmetic.Reals A.view X ∧ Descent.Path M.pred (link R flag d e) X := by
  have std : ∀ (k : ℕ) (x y : M.N), reach R (num R k) x y ↔ M.pred k x y :=
    R5TranslateEval.agrees R (Grammar.pairLaw R D)
  have eval (S : (M.N → Prop) → Prop) (ρ : ℕ → M.N) (η : ℕ → M.N → Prop) :
      (template flag).Real (fun k => reach R (symbols d e (num R Raw.fstIndex)
        (num R Raw.sndIndex) (num R Raw.succIndex) k)) S ρ η ↔
      ¬ ∃ X, S X ∧ Descent.Path M.pred (link R flag d e) X := by
    simp only [template, Second.Formula.Real]
    apply not_congr
    refine exists_congr fun X => and_congr Iff.rfl ?_
    cases flag <;>
      simp (disch := decide) [R5TranslateEnd.matrix, R5TranslateEnd.lookup, R5TranslateEnd.link,
        R5TranslateEnd.inside, Second.Formula.Real, Second.Formula.real_all, Second.Formula.real_imp,
        symbols, std, Descent.Path, Descent.At, link, Function.update_self, Function.update_of_ne]
  constructor
  · rintro h ⟨X, real, path⟩
    exact (eval _ _ _).mp (h (fun _ => R.zero) (fun _ => X) (fun _ => real)) ⟨X, real, path⟩
  exact fun h ρ η _ => (eval _ ρ η).mpr h

theorem reject (real : Arithmetic.Reals A.view X) (path : Descent.Path M.pred (link R flag d e) X) :
    ¬ Second.Valid (fun k => reach R (symbols d e (num R Raw.fstIndex)
      (num R Raw.sndIndex) (num R Raw.succIndex) k)) (Arithmetic.Reals A.view) (template flag) :=
  fun h => (valid_iff R A).mp h ⟨X, real, path⟩

end R5NewClock.Proof.End
