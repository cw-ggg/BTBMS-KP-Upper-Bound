import R5IblpBlock

namespace R5IblpHit
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.RealClock
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} (B : Ground M) (I E : M.F) (t : M.R)

/-- One query row, with the original low syntax and parameters. -/
def OnlyAt := ∀ p ρ, ∃ H, ∀ y, M.upper y H ↔ Hit B I E (body p ρ) t y

/-- An admitted family with no least element strictly below the query row. -/
def Tail := M.upper t I ∧ ∃ Z : M.F, (∃ s, M.upper s Z) ∧
  ∀ i, M.upper i Z → i ≠ t ∧ M.upper i I ∧ B.edge E i t ∧
    ∃ j, M.upper j Z ∧ B.edge E j i

variable {B I E t}

theorem only_of_tables (h : Tables B I E) (t : M.R) : OnlyAt B I E t := by
  intro p ρ
  obtain ⟨F,e⟩ := h p ρ
  exact ⟨row B F t,fun y => (read B F t y).trans (e t y)⟩

theorem bad_projection (h : OnlyAt B I E t) (a : Tail B I E t)
    (Q : M.F → M.R → Prop) (q : ∀ f, Readable f → Test (fun F y => Q (f F) y)) :
    ∃ H, ∀ y, M.upper y H ↔ ∃ D, Q D y := by
  obtain ⟨it,Z,⟨s,sz⟩,z⟩ := a
  let P : Body M := fun G i y => (i=t ∧ Q (row B G s) y) ∨
    (M.upper i Z ∧ ∃ j, M.upper j Z ∧ B.edge G j y)
  have step : Step P := by
    apply make_step
    intro X Γ F i y d b r
    refine ((Simple.eqR b (Term.const t)).and
      (q (fun G => row B G s) (Readable.slice (f:=id) (read_id M) B s) d r)).or
        ((Simple.elem b (Term.const Z)).and (exR ?_))
    intro Y Δ π m j l
    exact (Simple.elem l (Term.const Z)).and (B.edge_def (m.fam d) l (m.real r))
  obtain ⟨p,ρ,k⟩ := step.code
  obtain ⟨H,f⟩ := h p ρ
  have eq : body p ρ = P := funext fun F => funext fun i => funext fun y => propext (k F i y)
  rw [eq] at f
  have nt : ¬ M.upper t Z := fun e => (z _ e).1 rfl
  refine ⟨H,fun y => (f y).trans ?_⟩
  constructor
  · rintro ⟨U,F,g,m,r⟩
    rcases ((g t m).2.2 y).mp r with u|u
    · exact ⟨_,u.2⟩
    exact (nt u.1).elim
  rintro ⟨D,v⟩
  obtain ⟨F,e⟩ := binary_family B (E:=fun i x =>
    (i=t ∧ Q D x) ∨ (M.upper i Z ∧ M.upper x D)) fun i x =>
    ((Simple.eqR i (Term.const t)).and (q id (read_id M) (Term.const D) x)).or
      ((Simple.elem i (Term.const Z)).and (Simple.elem x (Term.const D)))
  have see (i) (u : M.upper i Z) (x) : B.edge F i x ↔ M.upper x D := by
    rw [e];simp [u,(z _ u).1]
  have atTop : row B (part B I E F t) s = D := by
    apply M.fam_ext
    intro x
    rw [read,(part_iff B I E F t).read,see s sz]
    exact and_iff_left ⟨(z s sz).2.1,(z s sz).2.2.1⟩
  refine ⟨I,F,?_,it,(e _ _).mpr (.inl ⟨rfl,v⟩)⟩
  intro i m
  refine ⟨m,fun _ l _ => l,?_⟩
  intro x
  rw [e]
  by_cases l : i=t
  · subst i
    simp [P,nt,atTop]
  simp only [P,l,false_and,false_or]
  apply and_congr_right
  intro u
  constructor
  · intro a'
    obtain ⟨j,r,b⟩ := (z i u).2.2.2
    exact ⟨j,r,(part_iff B I E F i).read.mpr ⟨(see j r x).mpr a',(z j r).2.1,b⟩⟩
  rintro ⟨j,r,b⟩
  exact (see j r x).mp ((part_iff B I E F i).read.mp b).1

theorem bad_iff (a : Tail B I E t) : OnlyAt B I E t ↔ LevelCA M 1 := by
  refine ⟨fun h => both_outputs.mpr ⟨B.low .num,?_⟩,
    fun d => only_of_tables (tables_CA B I E d) t⟩
  intro p l ρ
  obtain ⟨it,Z,⟨s,u⟩,r⟩ := a
  have diff := (r s u).1
  have par : Parameter (M:=M) (fun _ => ρ.f) := by
    intro _ _ _ _ _ _ _ _ b
    exact Simple.elem b (Term.const _)
  obtain ⟨Q,e,g⟩ := block B diff ρ p l _ par
  obtain ⟨A⟩ := M.fam
  have c : Readable (M:=M) (fun _ => A) := fun _ b => Simple.elem b (Term.const _)
  obtain ⟨H,f⟩ := bad_projection h ⟨it,Z,⟨s,u⟩,r⟩ (Q A) (fun j d => e (fun _ => A) j c d)
  obtain ⟨U,b⟩ := unary_family B.low (M:=M) (P:=fun y => ¬M.upper y H)
    (fun y => (Simple.elem y (Term.const H)).neg)
  refine ⟨U,fun y => (b y).trans ?_⟩
  exact (not_congr ((f y).trans (g A y).symm)).trans (not_not.trans (p.full_eval _).symm)

theorem bad_tables (a : Tail B I E t) : Tables B I E ↔ LevelCA M 1 :=
  ⟨fun h => (bad_iff a).mp (only_of_tables h t),tables_CA B I E⟩

#print axioms bad_projection
#print axioms bad_iff
#print axioms only_of_tables
#print axioms bad_tables
end
end R5IblpHit
