import R5IblpBad
import ZThree.Equality

/-! Fixed reversed-number order on singleton reals. The queried row is
    always the singleton of zero, even in nonstandard models. -/
namespace R5IblpHit
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.RealClock
open GapStudy.ThreeSort.Arithmetic GapStudy.Fragments OmegaY.PTO.Gap
open OneY.PairPTO.ACA (lessIndex)
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} (B : Ground M)

def IsCode (M : Model) (i : M.N) (x : M.R) := ∀ j, M.lower j x ↔ j=i

def sing (i : M.N) : M.R := (B.low.singles.nums i).choose

theorem sing_code (i : M.N) : IsCode M i (sing B i) := (B.low.singles.nums i).choose_spec

theorem num_unique {i j : M.N} {x : M.R} (a : IsCode M i x) (b : IsCode M j x) : i=j :=
  (b i).mp ((a i).mpr rfl)

theorem code_def {X} {Γ : Ctx M X} {i x} (d : Term Γ.num i) (e : Term Γ.real x) :
    Simple Γ (fun w => IsCode M (i w) (x w)) := by
  unfold IsCode
  refine allN ?_
  intro Y Δ π m j t
  exact (Simple.mem t (m.real e)).iff (Simple.eq t (m.num d))

def Reversed (I E : M.F) :=
  (∀ x, M.upper x I ↔ ∃ i, IsCode M i x) ∧
  ∀ x y, B.edge E x y ↔ ∃ i j, IsCode M i x ∧ IsCode M j y ∧ M.pred lessIndex j i

theorem reversed_exists : ∃ I E, Reversed B I E := by
  obtain ⟨I,h⟩ := unary_family B.low (M:=M) (P:=fun x => ∃ i, IsCode M i x)
    (fun x => exN (fun _ m _ i => code_def i (m.real x)))
  refine ⟨I,?_⟩
  obtain ⟨E,a⟩ := binary_family B (E:=fun x y => ∃ i j, IsCode M i x ∧ IsCode M j y ∧ M.pred lessIndex j i)
    (fun x y => exN (fun _ m _ i => exN (fun _ n _ j =>
      (code_def (n.num i) ((m.trans n).real x)).and
        ((code_def j ((m.trans n).real y)).and (Simple.rel lessIndex j (n.num i))))))
  exact ⟨E,h,a⟩

theorem tail_reversed {I E : M.F} (h : Reversed B I E) : Tail B I E (sing B B.zero) := by
  obtain ⟨Z,d⟩ := unary_family B.low (M:=M) (P:=fun x => ∃ i, IsCode M i x ∧ M.pred lessIndex B.zero i)
    (fun x => exN (fun _ m _ i => (code_def i (m.real x)).and (Simple.rel lessIndex (Term.const _) i)))
  refine ⟨(h.1 _).mpr ⟨_,sing_code B _⟩,Z,
    ⟨_,(d _).mpr ⟨_,sing_code B _,B.ar.lt_succ B.zero⟩⟩,?_⟩
  intro x a
  obtain ⟨i,c,l⟩ := (d x).mp a
  refine ⟨?_,(h.1 x).mpr ⟨_,c⟩,(h.2 _ _).mpr ⟨_,_,c,sing_code B _,l⟩,
    sing B (B.succ i),(d _).mpr ⟨_,sing_code B _,B.ar.linear.trans _ _ _ l (B.ar.lt_succ i)⟩,
    (h.2 _ _).mpr ⟨_,_,sing_code B _,c,B.ar.lt_succ i⟩⟩
  rintro rfl
  have e := num_unique c (sing_code B _)
  exact B.ar.linear.irrefl _ (e ▸ l)

theorem reverse_hit {I E : M.F} (h : Reversed B I E) :
    OnlyAt B I E (sing B B.zero) ↔ LevelCA M 1 := bad_iff (tail_reversed B h)

def Consequence (q : Declared.Order) := ∀ (M : Model) (B : Ground M) I E,
  Reversed B I E → OnlyAt B I E (sing B B.zero) → WO M q

theorem same_program (q : Declared.Order) : Consequence q ↔ derives (Tagged.T 1) q := by
  rw [level_WO]
  constructor
  · intro h M n l
    obtain ⟨B⟩ := ground n l
    obtain ⟨I,E,g⟩ := reversed_exists B
    exact h M B I E g ((reverse_hit B g).mpr l)
  exact fun h M B _ _ g a => h M B.ar.model ((reverse_hit B g).mp a)

theorem actual_cut : sSup {a : Ordinal.{0} | ∃ q : Declared.Order, Consequence q ∧ q.otp=a} =
    IBLP.Shift.R (IBLP.op IBLP.D 2) := by
  simp_rw [same_program]
  exact (Joint.pi2_ca 0).2

theorem all_proper (u : ℕ) : ∃ q : Declared.Order, Consequence q ∧
    IBLP.Shift.R (IBLP.op (IBLP.op IBLP.D 2) u) < q.otp ∧ q.otp < IBLP.Shift.R (IBLP.op IBLP.D 2) := by
  obtain ⟨p,h,l,d⟩ := Joint.child_witness 0 u
  exact ⟨p.declared,(same_program _).mpr h,l.trans_eq p.same_type.symm,p.same_type.trans_lt d⟩

#print axioms reversed_exists
#print axioms tail_reversed
#print axioms reverse_hit
#print axioms same_program
#print axioms actual_cut
#print axioms sing_code
#print axioms num_unique
#print axioms code_def
#print axioms all_proper
end
end R5IblpHit
