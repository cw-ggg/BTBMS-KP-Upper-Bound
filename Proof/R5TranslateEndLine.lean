import R5TranslateEndHead

/-! 从真实的原行直接提取前提。带守卫的根和蕴涵前件都不可能是存在式。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5TranslateEnd
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open R5AdmissibleModel
noncomputable section
variable {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop} (R : RawModel W)

theorem four_lt {t : ℕ} (u : t=5 ∨ t=6) : num R 4 < num R t := by
  have a (i : ℕ) : num R i < num R (i+1) := by
    rw [num,R.s]; exact R.M.lt_next _
  rcases u with rfl|rfl
  · exact a 4
  exact (a 4).trans (a 5)

theorem guard_root (b : Bool) (d e : α) :
    R.left (R.left (R.right (R.right (source R b d e)))) = num R 4 := by
  unfold source GapStudy.ThreeSort.Arithmetic.liftFormula GapStudy.ThreeSort.Tagged.statement
    OneY.PairPTO.ACA.Second.Formula.imp
  simp only [encode,neg,R.right_pair,R.left_pair]
  cases b <;> exact R.left_pair _ _

theorem not_gen (b : Bool) (d e x u : α) {t : ℕ} (h : t=5 ∨ t=6) :
    source R b d e ≠ gen R t x u := by
  obtain ⟨g,q,v⟩ := source_imp R b d e
  intro eq
  have s := congrArg (fun y => R.left (R.right y)) (v.symm.trans eq)
  simp only [imp,gen,neg,ex,R.right_pair,R.left_pair] at s
  exact (four_lt R h).ne s

theorem not_elim (b : Bool) (d e x u v : α) {t : ℕ} (h : t=5 ∨ t=6) :
    source R b d e ≠ imp R (ex R t x u) v := by
  intro eq
  have p := guard_root R b d e
  rw [eq] at p
  simp only [imp,neg,ex,R.right_pair,R.left_pair] at p
  exact (four_lt R h).ne p.symm

def Rule (h p : α) := Leaf R (slot R h (top R h)) ∨
  ∃ q, Prior R h (top R h) q ∧ Prior R h (top R h) (imp R q p)

theorem rule {h d e : α} {b : Bool} (a : Check R h)
    (v : stmt R h (top R h) = source R b d e) : Rule R h (source R b d e) := by
  have m : top R h < R.S (top R h) := by rw [R.s]; exact R.M.lt_next _
  have step := (a.step R m).2.2.2
  unfold stmt at v
  rw [v] at step
  rcases step with l|⟨k,s⟩|⟨_,q|q⟩|⟨_,⟨_,q⟩|⟨_,q⟩⟩
  · exact .inl l
  · exact .inr ⟨_,k,s⟩
  · exact (not_gen R b d e _ _ (.inl rfl) q).elim
  · exact (not_gen R b d e _ _ (.inr rfl) q).elim
  · exact (not_elim R b d e _ _ _ (.inl rfl) q).elim
  exact (not_elim R b d e _ _ _ (.inr rfl) q).elim

section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] (r : RawModel (E L))

theorem accepted {h : N L} : Accepted L B h ↔ Strict r h := by
  rw [← pass_checked,Machine.Pass,(proj L r).1,(proj L r).2]; rfl

theorem refines {h : N L} : Accepted L B h ↔
    Accepted L D h ∧ Matches r (r.right h) := by
  rw [accepted r,R5UpperTranslation.accepted L r]; rfl

end
end
end R5TranslateEnd
