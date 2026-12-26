import R5TranslateLogicRows
import R5TranslateProgramUnified

/-! 保留实际 `program` 的三种检查和燃料，只另核对逻辑叶。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5TranslateLogic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation R5TranslatePool R5AdmissibleSemantics
open R5TruthLogic (Logical)
open R5TranslateRows (ValidAt Axioms budget rank width)
open R5UpperChecker (checker pr_logic pr_sorts)
open R5TranslateSymbols (P)
open R5TranslateProgram (Data DiagramFor LeavesAt I OpenLeaf)
noncomputable section

def program := R5TranslateProgram.stack (R5TranslateVerified.leaves.both checks)

theorem standard (h : ℕ) : Machine.Pass RawModel.standardModel program h ↔
    checker.verify (R5UpperChecker.tag h) (R5UpperChecker.val h) :=
  R5TranslateVerified.pass_standard program h

theorem program_head (p e : ℕ) : OneY.PairPTO.ACA.standard (indexOf program.head.code) p e ↔ checker.verify p e := by
  rw [Machine.std_test,R5AdmissibleRoot.accepts,Nat.unpair_pair]

variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    {F : R5UpperTruth.Frame L} {G : L.M} {J : F.Context G}

theorem entries_uniform {base route : Obj V}
    (inside : ∀ a r, Graph.Entry (inL V) route a r → Mem (inL V) r base)
    (one : ∀ a r s, Graph.Entry (inL V) route a r → Graph.Entry (inL V) route a s → r=s) :
    Uniform L (entries L route) base := by
  refine ⟨tall (Graph.entry 0 1 2),?_⟩
  rintro M sub n m a i j x y f g ⟨r,_,h,u⟩ ⟨s,_,t,v⟩ l k
  obtain rfl := one _ _ _ h t
  refine ⟨_,_,_,le_rfl,?_,u,v⟩
  intro z
  unfold names
  split
  · exact M.fixed (sub _ (inside _ _ h))
  split <;> assumption

variable [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L)) {h d : N L}
    {b : Bool} {A : AtomRule (inL V)}

include R in
theorem joint (h : N L) : Accepted L program h ↔
    Accepted L R5TranslateProgram.program h ∧ Accepted L B h := by
  rw [program,R5TranslateProgram.stack_accepted _ R,R5TranslateProgram.program,
    R5TranslateProgram.stack_accepted _ R,accepted R]
  change (_ ∧ _ ∧ R5TranslateVerified.Tests R h ∧ Tests R h) ↔
    (_ ∧ _ ∧ R5TranslateVerified.Tests R h) ∧ _ ∧ _
  tauto

theorem records (h x y t : N L) : (Machine.Cert R program h x y t ↔ Record L program h x y t) ∧
    (Record L program h x y t ↔ Record L P h x y t) ∧
    (Record L program h x y t ↔ Record L R5TranslateProgram.program h x y t) :=
  ⟨R5TranslateSymbols.cert_iff R x y t,Iff.rfl,Iff.rfl⟩

theorem comparison : E L (indexOf (Machine.implementation program).index) = Machine.Cmp R program :=
  Machine.same program R

variable {R} {W : DiagramFor J R A h d}

def Rest (J : F.Context G) (R : RawModel (E L)) (h : N L) {D : AtomRule (inL V)} (Q : Diagram R D) :=
  ∃ e, ValidAt J e ∧ ∀ i, i < R.S (top R h) → OpenLeaf R h i →
    ¬Run R (leafTest pr_logic) (slot R h i) →
    (R5TranslateVerified.Number R (slot R h i) ∨ Run R (leafTest pr_sorts) (slot R h i)) →
    ∀ (n : N L) σ f, budget R (R5TranslateRows.cap R h (width J R)) (rank R i 2) n →
    I J Q (stmt R h i) n.val σ f → PropAx (inL V) n.val f ∨ J.Leaf n.val f ∨ e n.val f

theorem rest_iff (data : Data J R program h b d) (one : Single A) (t : Uniform L A J.n) :
    LeavesAt J W h ↔ Rest J R h W := by
  obtain ⟨ok,e⟩ := (joint R h).mp data.accepted
  have a := ((R5TranslateProgram.checks R h).mp ok).2.2
  have c := R5TranslateSymbols.compatible R J (R5TranslateSymbols.faithful R) data.shared
  have u := R5TranslateSymbols.oneFor J R A one c
  rw [R5TranslateProgram.leaves_iff J W a u]
  constructor
  · rintro ⟨f,v,k⟩
    exact ⟨f,v,fun i m l _ _ => k i m l⟩
  rintro ⟨f,v,k⟩
  obtain ⟨Y,y⟩ := W.project
  have dec := R5TranslateSymbols.decodeFor J R A one c W y
  refine ⟨_,valid_union J (valid J) v,?_⟩
  intro i m l n σ g r x
  by_cases hit : Run R (leafTest pr_logic) (slot R h i)
  · exact .inr (.inr (.inl (logic_row u (uniform c t) x.1 dec e m hit x.2)))
  exact (k i m l hit (l.2.2.imp_right (fun z => z.resolve_right hit)) n σ g r x).imp_right
    (fun z => z.imp_right Or.inr)

end
end R5TranslateLogic
