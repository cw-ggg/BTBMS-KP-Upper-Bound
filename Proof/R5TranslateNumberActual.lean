import R5TranslateNumberRows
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
open R5TranslateImp (runs Correct tests Graphs Shared prog)
open R5TranslateSymbols (P fuel Reserved ruleFor)
open R5TranslateProgram (program)

/-- P 保留了非保留号的每个实际燃料检验。 -/
theorem unchanged {k : N L} (off : ∀ j, Reserved j → k ≠ num R j) (x y t : N L) :
    R5UpperTruth.Yes fuel k x y t ↔ R5UpperTruth.Yes (Fuel D) k x y t := by
  have v := R5TranslateSymbols.outside R off x y t
  simp only [Machine.Yes,pair_eq L R] at v
  exact v

theorem agree_iff (k : ℕ) : Agrees R P k ↔ Reserved k ∨ Agrees R D k := by
  by_cases a : Reserved k
  · exact iff_of_true (R5TranslateSymbols.faithful R k a) (.inl a)
  have h (j) (r : Reserved j) : num R k ≠ num R j := fun e => a ((digits R e).symm ▸ r)
  have eq : runs fuel (num R k) = runs (Fuel D) (num R k) := by
    funext x y; exact propext (exists_congr (unchanged R h x y))
  unfold Agrees; rw [or_iff_right a]; exact Iff.of_eq (congrArg (· = E L k) eq)

/-- 修正前后全部程序的停机关系相同，当且仅当 D 本来就在三保留号上正确。 -/
theorem equivalent : (∀ k : N L, runs fuel k = runs (Fuel D) k) ↔ Correct R (Fuel D) := by
  constructor
  · intro h j m x y
    rw [← h]; exact R5TranslateSymbols.correct_P R j m x y
  intro c k
  by_cases e : ∃ j, Reserved j ∧ k = num R j
  · obtain ⟨j,m,rfl⟩ := e
    rw [R5TranslateSymbols.faithful R j m]
    funext x y; exact propext (c j m x y).symm
  funext x y
  exact propext (exists_congr (unchanged R (fun j m k => e ⟨j,m,k⟩) x y))

theorem laws_P (a : R5TranslateLeaves.Equations R) (b : Correct R (Fuel D)) (c d : N L) :
    Laws R P c d := by
  have eq := (equivalent R).mpr b
  have g (k : N L) : graph R P k = graph R D k := eq _
  obtain ⟨u,t,y,p,j,m,r,s⟩ := laws_D R D rfl a c d
  constructor <;> simp only [g,show Fuel P=fuel from rfl,eq] <;> assumption

theorem graph_num (c : Nat.Partrec.Code) :
    (T.graph T.arg).eval R (num R (indexOf c)) = num R (Raw.runIndex c) := by
  rw [graph_eq,R5TranslateLeaves.name,R5TranslateLeaves.term_num R (R5TranslateLeaves.layer_pair R),
    R5TranslateLeaves.idx_std]
  change num R (Raw.runIndex (R5TranslateLeaves.text (indexOf c))) = _
  rw [R5TranslateLeaves.text_index]

/-- 此处三保留号均由 P 的内部方程承担。 -/
structure Arithmetic : Prop where
  less : Agrees R P lessIndex
  zero : Agrees R P Raw.zeroIndex
  lookup : Agrees R P Raw.lookupIndex
  add : Agrees R P (Raw.runIndex PA.add)
  mul : Agrees R P (Raw.runIndex PA.mul)

variable {R J}

theorem Arithmetic.core (a : Arithmetic R) : Core R P := by
  have f := R5TranslateSymbols.faithful R
  refine ⟨f _ (.inl rfl),f _ (.inr (.inl rfl)),?_,?_,a.less⟩
  · intro x y
    have z := a.zero
    unfold Agrees Raw.zeroIndex at z
    change graph R P (num R (indexOf .zero)) x y ↔ _
    rw [graph,graph_num,z]; exact R.zero_graph _ _
  intro x y
  change graph R P (num R (indexOf .succ)) x y ↔ _
  rw [graph,graph_num]
  exact (R5TranslateSymbols.succ_iff R x y).trans (R.succ_graph _ _)

theorem Arithmetic.fixed (a : Arithmetic R) :
    Form.Matches R P (inductionOn lessIndex) ∧ Form.Matches R P (liftF PA.axiomPair) ∧
    Form.Matches R P (liftF RawSyntax.order) ∧ Form.Matches R P (liftF RawSyntax.coding) := by
  have k := a.core
  have less := a.less
  have l := k.left
  have r := k.right
  have z := a.zero
  have u := a.lookup
  have j := a.add
  have m := a.mul
  have h : Agrees R P Raw.succIndex := R5TranslateSymbols.faithful R _ (.inr (.inr rfl))
  unfold Agrees at less l r z u j m h
  unfold Raw.succIndex at h
  unfold Raw.zeroIndex at z
  unfold Raw.lookupIndex at u
  unfold Raw.fstIndex at l
  unfold Raw.sndIndex at r
  simp only [Form.Matches,inductionOn,Formula.allSet,Formula.all,Formula.imp,PA.axiomPair,
    RawSyntax.order,RawSyntax.coding,RawSyntax.pair,RawSyntax.call,RawSyntax.run,RawSyntax.lt,
    Transfer.all',Transfer.alt,Transfer.arr,Transfer.iff',liftF,less,l,r,z,h,u,j,m,true_and]

variable {A : AtomRule (inL V)} {d e : N L}

theorem uses (R : RawModel (E L)) (g : Graphs J (tests fuel d e)) (s : Shared J (tests fuel d e))
    (z : N L) (p : Form) :
    p.Uses R z (Form.Atom R J (ruleFor J R A d e) P) ↔ p.Uses R z (Outside R J A d e) := by
  induction p with
  | eqn | mem => exact Iff.rfl
  | rel | flex => exact route A g s R _
  | nt _ ih | ex _ _ _ ih => exact ih
  | con _ _ ih jh => exact and_congr ih jh
end
end R5TranslateNumber
