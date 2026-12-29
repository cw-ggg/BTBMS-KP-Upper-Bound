import R5KUniformSourceProgram

/-! 重建原 WO 末句。这里只需无搜索码，域为全部自然数。 -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5200
noncomputable section
namespace R5KUniformSource.Syntax
open Nat.Partrec (Code)
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OmegaY.PTO.Gap Thin R5UpperChecker
open Formula

def lastWO (c : Code) :=
  Eliminate.translate (Reduct.tr (Descent.declaredWO none (indexOf c)))

theorem testP (x y : ℕ) : Primrec (fun c => Eliminate.atom
    (2*indexOf (RawSyntax.plain c)+2) x y) := by
  have eq (c : Code) : Eliminate.atom (2*indexOf c+2) x y =
      Eliminate.test (BareRun.testFormula c) x y := by
    unfold Eliminate.atom
    rw [if_neg (by omega),show (2*indexOf c+2-2)/2 = indexOf c by omega]
    simp [BareRun.formula,indexOf]
  simp only [eq,Eliminate.test,BareRun.testFormula,BareRun.call]
  have a (w i j : ℕ) : Primrec (fun c => (BareRun.program (RawSyntax.plain c)).form w i j) :=
    runP.comp (Primrec.id.pair (Primrec.const (w,i,j)))
  repeat' with_reducible first
    | apply a | apply restrictP.comp | apply bdP | pr_f

theorem lastP : Primrec (fun c => lastWO (RawSyntax.plain c)) := by
  have eq (r : ℕ) : Reduct.width (Descent.declaredWO none r) = 5 := rfl
  simp only [lastWO,Reduct.tr,eq]
  simp only [Descent.declaredWO,Descent.linearWithin,Descent.descending,
    Descent.edge,Formula.imp,Formula.all,Reduct.body,Eliminate.translate]
  repeat' with_reducible first | apply testP | pr_f
end R5KUniformSource.Syntax
