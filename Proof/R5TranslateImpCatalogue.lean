import R5TranslateImpGraphs
import R5TranslateImpRows
import R5TranslateEnd

/-! 有界程序图原子判定与实际语法池。原子的同号单值性独立处理。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5TranslateImp
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second BoundedDef Parse Truth
open R5AdmissibleModel R5AdmissibleSemantics R5UpperKB R5UpperTranslation R5TranslateEnd
open R5TranslatePool (Diagram)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
  {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)

def catalogue : Catalogue L J.n where
  formula := relation
  slots := args J.σ
  matrix := matrix
  fits := by
    intro k i j l
    match l with
    | 0 => exact .inl rfl
    | 1 => exact .inr (.inl rfl)
    | 2 => exact .inr (.inr (J.slots (domain k)))
    | _+3 => exact .inr (.inr (J.slots (port (k-5))))
  terms := by
    intro X Γ i j a b k l
    match l with
    | 0 => exact a
    | 1 => exact b
    | 2 => exact Term.const _
    | _+3 => exact Term.const _
  bounded := by
    intro k
    refine ⟨rfl,?_⟩
    funext i j l
    match l with
    | 0 | 1 | 2 => rfl
    | _+3 =>
      change J.σ (port (k+9-5)) = J.σ (port 4)
      congr 1
      unfold port
      omega

variable [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L))
  {h d : N L} {b : Bool} {c : R5AdmissibleRoot.Checker} (P : Machine.Parts c)

theorem supply (d e : N L) : Supply ((catalogue J).rule (env R d e)) (Atom J) J.n (env R d e) :=
  (catalogue J).supply_env R d e

/-- 当域标签为零时，`catalogue_copy` 可能选择别的填充值。
    如果填充值不同，则用已核对的输出方程在指定字典上重新建池。 -/
theorem actual (ok : Strict R h) (m : R.left (R.right h) = Tag R b d)
    (code : lastProg.val R (R.right h) = source R b d (R.right (R.right h))) :
    ∃ Q : Diagram R ((catalogue J).rule (env R d (R.right (R.right h)))),
      ∃ T q, Q.Reads T ∧ Copy R J h Q.d T Q.I (Atom J) b d q := by
  obtain ⟨b',d',Q,T,q,r,a⟩ := catalogue_copy J (R:=R) ok (catalogue J)
  have tag : Tag R b' d' = Tag R b d := a.domain.symm.trans m
  have eq : b'=b := by
    cases b' <;> cases b <;> simp [Tag,S_ne R,Ne.symm (S_ne R d)] at tag ⊢
  subst b'
  by_cases s : d'=d
  · subst d'; exact ⟨Q,T,q,r,a⟩
  cases b with
  | true => exact (s (R.succ_injective tag)).elim
  | false =>
    obtain ⟨W⟩ := R5TranslatePool.graph R ((catalogue J).rule (env R d (R.right (R.right h))))
    obtain ⟨Y,y⟩ := W.project
    obtain ⟨z,v⟩ := copy_of_code W J ok y m code (supply J R d _)
    exact ⟨W,Y,z,y,v⟩

end
end R5TranslateImp
