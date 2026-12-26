import R5TranslateMatrixStep
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5TranslateMatrix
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

include dec tags

/-- 即使 `p` 的深度不标准，也只在模型里沿真子码归纳。 -/
theorem stable (m : Matrix R y p) (a : Covered J R D p) : Stable Q J y p := by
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
  refine (equivalence Q T).mpr (step dec tags ((h j).mp u) (a j v) ?_)
  intro i b e
  exact (equivalence Q T).mp (ih i b ((g i).mpr (b.1.le.trans v)) ((h i).mpr e))

theorem matrix (m : Matrix R y p) (a : Covered J R D p) : MatrixRead J Q y p := by
  obtain ⟨_,r,s⟩ := stable dec tags m a
  refine ⟨_,r,?_⟩
  intro ρ x Z W t
  apply s
  constructor
  · intro i; simp [push]
  intro i n; simp [push,n]

end
end R5TranslateMatrix
