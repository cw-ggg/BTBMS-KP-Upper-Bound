import R5KOmegaOneWO
import R5UpperChecker

/-! 重用上界的公式编码与逻辑叶。此处的非逻辑叶只取固定 Ω 命名理论。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace R5KUniformSource.Derivation
open OneY.PairPTO.ACA.Second Formula OmegaY.PTO.Gap.Thin GapStudy.Separation
open R5UpperChecker R5KOmegaOneRule
open scoped Classical

def guardAt (x : ℕ) (p : Formula) :=
  let y := R5UpperChecker.val (snd (left p))
  x ≠ y ∧ p = (bel x y).and (right p)

theorem m_ex (s : Bool) (x : ℕ) (p : Formula) : Matrix s (.ex x p) ↔
    Matrix s p ∧ (s = false ∨ guardAt x p) := by
  constructor
  · intro h
    cases h with
    | exists' _ e a => exact ⟨a,.inl e⟩
    | bd _ _ e a =>
      exact ⟨.both (.mem ..) a,.inr (by
        simp [guardAt,bel,left,right,fst,snd,arg,formulaCode,R5UpperChecker.tag,R5UpperChecker.val,read_code,show ∀ x y, R5UpperChecker.read (Nat.pair 1 (Nat.pair 0 (Nat.pair x y))) = bel x y from fun x y => read_code (bel x y),e])⟩
  rintro ⟨h,rfl|l⟩
  · exact .exists' _ rfl h
  have change := l.2 ▸ h
  exact (show Matrix s (.ex x ((bel x _).and (right p))) from
    .bd _ _ l.1 (by cases change with | both a b => exact b)) |> fun v =>
      (congrArg (fun q => Matrix s (.ex x q)) l.2).mpr v

theorem pr_matrix (s : Bool) : PrimrecPred (Matrix s) := by
  refine ⟨fun _ => Classical.propDecidable _,?_⟩
  apply simple _ (fun z =>
    let p := z.1
    let b := z.2.getD 0 false
    if op p = 0 then true else if op p = 1 then decide (fst p = 0) else
    if op p = 3 then b else if op p = 4 then b && z.2.getD 1 false else
    if op p = 5 then if s = false ∨ guardAt (fst p) (right p) then b else false else false)
  · have ok : PrimrecRel guardAt := by
      change PrimrecPred (fun z : ℕ × Formula => guardAt z.1 z.2)
      simp only [guardAt,left,right,fst,snd,arg,bel,ne_eq]
      repeat' pr_b
    simp only [op,right,fst,snd,arg]
    repeat' first | with_reducible apply ok.comp | pr_b
  intro p
  cases p <;> rw [Bool.eq_iff_iff,decide_eq_true_eq] <;>
    simp [calls,op,left,right,R5UpperChecker.inside,fst,snd,arg,formulaCode,R5UpperChecker.tag,R5UpperChecker.val,read_code,m_ex]
  · exact .eq ..
  · exact ⟨fun h => h.symm ▸ Matrix.mem _ _,fun h => by cases h; rfl⟩
  · intro h; cases h
  · exact ⟨.neg,fun h => by cases h; assumption⟩
  · exact ⟨fun h => .both h.1 h.2,fun h => by cases h; constructor <;> assumption⟩
  · exact and_comm
  · intro h; cases h

def leaf (q p : Formula) := p = Schema.lMarker ∨ p = marker ∨ p = R4Logic.Small.extension.form ∨
  p = .ex 2 R4Logic.Small.pairing.form ∨ p = .ex 1 R4Logic.Small.union.form ∨
  Matrix true q ∧ ¬q.free false 2 ∧ p = .ex 2 (R4Logic.Source.sep q) ∨
  Matrix true q ∧ ¬q.free false 3 ∧ p = gather q ∨
  Matrix false q ∧ ¬q.free false 1 ∧ p = Schema.foundation q

theorem pr_leaf : PrimrecRel leaf := by
  change PrimrecPred (fun z : Formula × Formula => leaf z.1 z.2)
  simp only [leaf,R4Logic.Source.sep,Val.Bounded.every,gather,Schema.collect,Schema.foundation,
    bounded,Formula.all]
  repeat' first | with_reducible apply (pr_matrix _).comp | leaf_pr

theorem leaf_iff (p : Formula) : (∃ q, leaf q p) ↔ p ∈ named := by
  constructor
  · rintro ⟨q,rfl|rfl|rfl|rfl|rfl|⟨m,f,rfl⟩|⟨m,f,rfl⟩|⟨m,f,rfl⟩⟩
    · exact .inl rfl
    · exact .inr Rule.top
    · exact .inr Rule.ext
    · exact .inr Rule.pair
    · exact .inr Rule.union
    · exact .inr (Rule.sep m f)
    · exact .inr (Rule.collect m f)
    exact .inr (Rule.induct m f)
  rintro (rfl|h)
  · exact ⟨.eq 0 0,.inl rfl⟩
  change Rule _ at h
  cases h with
  | @sep q m f | @collect q m f | @induct q m f => exact ⟨q,by simp [leaf,m,f]⟩
  | _ => exact ⟨.eq 0 0,by simp [leaf]⟩
end R5KUniformSource.Derivation
