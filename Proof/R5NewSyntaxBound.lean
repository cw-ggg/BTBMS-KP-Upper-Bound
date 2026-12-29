import R5NewSyntax
import R5NewLogicBound

/-! §5 与原站位、关系语义树的接口。 -/
set_option autoImplicit false
namespace R5NewSyntax
open GapStudy.ThreeSort.Arithmetic.Primitive R5NewStation R5NewLogic
variable (q : Presented)

theorem fits : Fits (program q) q := fun d b s => finite q (actual q) b d s

theorem decodes : Decodes (program q) q := decode q

theorem fragment (d : ℕ) (h : R5TriUpper.start q d) : Fragment (program q) d := by
  have a := (R5NewStation.start q d).mpr h
  exact fits q d (base q) fun _ e => (rules q).start_mono e a

theorem refutable (h : Minima q) : ∃ d, Search.refuted (program q) d = true :=
  stops (decodes q) h
end R5NewSyntax
