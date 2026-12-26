import R5TranslateCombined
import R5TranslateFixed
import R5TranslateEvalLaws

/-! 关系原子的读值参数改用实际 C，其余递推直接调用 Matrix.step。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5TranslateCombined.Eval
open R5TranslateMatrix
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation R5TranslateVerified
open R5TranslatePool (AtomRule Diagram Maps Bundle recover small)
open R5TranslateNumber (State Call Room Tracks Reads Tags Form MatrixRead)
open Raw (PR PRPred)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L))
    {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)
open R5TranslateRows (Decoder)
open R5TranslateNumber (Independent)

variable {R J} {D : AtomRule (inL V)} {Q : Diagram R D} {d : Obj V}
    {k y p : N L} (dec : Decoder R Q.d d Q.I) (tags : Tags R J D)

variable {C : Machine.Parts R5UpperChecker.checker}

def CoveredBy (J : F.Context G) (R : RawModel (E L)) (D : AtomRule (inL V))
    (C : Machine.Parts R5UpperChecker.checker) (p : N L) :=
  ∀ j, j ≤ p → R.left j = num R 1 → Form.Atom R J D C (R.left (R.right j))

include dec tags

/-- 即使 `p` 的深度不标准，也只在模型里沿真子码归纳。 -/
theorem stable_by (m : Matrix R y p) (a : CoveredBy J R D C p) : Stable Q J y p := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  obtain ⟨T⟩ := tables R
  obtain ⟨c,h⟩ := R5TranslateShifts.test_set R y (pr_matrix PR.id.left PR.id.right)
  simp only [R.left_pair,R.right_pair] at h
  have g (k : N L) : Mem (inL V) k.val (R.S p).val ↔ k ≤ p := by
    rw [← order L R,R.s,R.M.lt_next_iff]
  have formula : Def (inL V) {id} (fun j => Mem (inL V) j (R.S p).val →
      Mem (inL V) j c → Compare Q T J y.val j) :=
    (Def.mem ident (.const _)).imp ((Def.mem ident (.const _)).imp (bounded Q T J y))
  refine (equivalence Q T).mp (R5TranslatePool.induction formula ?_ m.2.2.1
    ((g p).mpr le_rfl) ((h p).mpr m))
  intro j x _ ih l u
  have v := (g j).mp l
  by_cases atom : R.left j = num R 1
  · apply (equivalence Q T).mpr
    rw [rel_of atom]
    exact ⟨_,R5TranslateNumber.rel (P:=C) (a j v atom),fun _ _ e => by simp only [e.1]⟩
  refine (equivalence Q T).mpr (step dec tags ((h j).mp u) (fun r => (atom r).elim) ?_)
  intro i b e
  exact (equivalence Q T).mp (ih i b ((g i).mpr (b.1.le.trans v)) ((h i).mpr e))

theorem matrix_by (m : Matrix R y p) (a : CoveredBy J R D C p) : MatrixRead J Q y p := by
  obtain ⟨_,r,s⟩ := stable_by dec tags m a
  refine ⟨_,r,?_⟩
  intro ρ x Z W t
  apply s
  constructor
  · intro i; simp [push]
  intro i n; simp [push,n]

end
end R5TranslateCombined.Eval
