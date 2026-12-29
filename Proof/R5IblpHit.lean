import KPLevels.RealSolver

/-! Closed prefixes with the original strict past, before testing the order. -/
namespace R5IblpHit
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.RealClock
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} (B : Ground M) (I E : M.F)

abbrev Body (M : Model) := M.F → M.R → M.R → Prop

def Good (P : Body M) (U F : M.F) :=
  ∀ i, M.upper i U → M.upper i I ∧
    (∀ j, M.upper j I → B.edge E j i → M.upper j U) ∧
    ∀ y, B.edge F i y ↔ P (part B I E F i) i y

def Hit (P : Body M) (i y : M.R) :=
  ∃ U F, Good B I E P U F ∧ M.upper i U ∧ B.edge F i y

def body (p : Low) (ρ : Env M) : Body M := fun G i y => p.eval (input ρ i y G)

def Table (P : Body M) := ∃ F, ∀ i y, B.edge F i y ↔ Hit B I E P i y

def Tables := ∀ p ρ, Table B I E (body p ρ)

theorem hit_def (p : Low) (ρ : Env M) : BinaryAt (M:=M) false 1 (Hit B I E (body p ρ)) := by
  intro X Γ i y a b
  unfold Hit
  refine exF ?_
  intro Y Δ π m u e
  refine exF ?_
  intro Z Θ σ n f d
  refine (Simple.and ?_ ((Simple.elem ((m.trans n).real a) (n.fam e)).and
    (B.edge_def d ((m.trans n).real a) ((m.trans n).real b)))).toDef _ _
  unfold Good
  refine allR ?_
  intro W Λ τ l j h
  refine (Simple.elem h ((n.trans l).fam e)).imp ((Simple.elem h (Term.const _)).and (Simple.and ?_ ?_))
  · refine allR ?_
    intro A Φ ξ k v r
    exact (Simple.elem r (Term.const _)).imp ((B.edge_def (Term.const _) r (k.real h)).imp
      (Simple.elem r ((n.trans (l.trans k)).fam e)))
  refine allR ?_
  intro A Φ ξ k v r
  exact (B.edge_def ((l.trans k).fam d) (k.real h) r).iff
    (part_eval B I E p ρ ((l.trans k).fam d) (k.real h) r)

theorem tables_CA (t : LevelCA M 1) : Tables B I E :=
  fun p ρ => positive_family B t (hit_def B I E p ρ)

variable {B I E}

theorem tables_step (t : Tables B I E) {P : Body M} (d : Step P) : Table B I E P := by
  obtain ⟨p,ρ,h⟩ := d.code
  have eq : body p ρ = P := funext fun F => funext fun i => funext fun y => propext (h F i y)
  rw [←eq]
  exact t p ρ

theorem guarded (e : Clock B I E) (p : Low) (ρ : Env M) :
    Table B I E (body p ρ) ↔ ∃ F, Solution B I E p ρ F := by
  let S := recursion e p ρ
  constructor
  · rintro ⟨F,h⟩
    have hit : ∀ i y, B.edge F i y ↔ S.Hit i y := h
    let P := fun i => ∀ y, B.edge F i y ↔ S.step F i y
    have d : Simple (realCtx M) P := by
      refine allR ?_
      intro X Γ π m x t
      exact (B.edge_def (Term.const F) (m.real (realId M)) t).iff
        (S.step_def (Term.const F) (m.real (realId M)) t)
    have r : S.Solves F := by
      apply S.wf.simple B.low d
      intro i a ih
      obtain ⟨U,b⟩ := unary_family B.low (M:=M) (P:=fun j => S.domain j ∧ S.prior j i)
        (fun t => (S.dom_def t).and (S.prev_def t (Term.const i)))
      have g : S.Correct U F := by
        intro j u
        obtain ⟨v,k⟩ := (b j).mp u
        exact ⟨v,fun z l q => (b z).mpr ⟨l,e.2.1 _ _ _ l v a q k⟩,ih j v k⟩
      obtain ⟨V,G,c,t⟩ := S.extend g a (fun j l q => (b j).mpr ⟨l,q⟩)
      have f (j) (w : M.upper j V) (y) := (hit j y).trans (S.agree c w y)
      exact fun y => (f i t y).trans (((c i t).2.2 y).trans
        (S.dep a (fun j l q => f j ((c i t).2.1 j l q)) y).symm)
    exact ⟨F,fun i a => ⟨_,part_iff B I E F i,r i a⟩⟩
  rintro ⟨F,s⟩
  have good : S.Correct I F := by
    intro i a
    obtain ⟨G,g,r⟩ := s i a
    obtain rfl : G = part B I E F i := M.fam_ext fun z => (g z).trans (part_iff B I E F i z).symm
    exact ⟨a,fun _ l _ => l,r⟩
  obtain ⟨H,b⟩ := binary_family B (E:=fun i y => M.upper i I ∧ B.edge F i y)
    (fun a t => (Simple.elem a (Term.const I)).and (B.edge_def (Term.const F) a t))
  refine ⟨H,fun i y => (b i y).trans ?_⟩
  constructor
  · rintro ⟨a,l⟩
    exact ⟨I,F,good,a,l⟩
  intro u
  have a := u.choose_spec.choose_spec
  have m : M.upper i I := (a.1 i a.2.1).1
  exact ⟨m,(S.agree good m y).mp u⟩

theorem only_hit (B : Ground M) : (∀ I E, Clock B I E → Tables B I E) ↔ Scheme B := by
  constructor
  · exact fun t I E e p ρ => (guarded e p ρ).mp (t I E e p ρ)
  exact fun t I E e p ρ => (guarded e p ρ).mpr (t I E e p ρ)

#print axioms hit_def
#print axioms tables_CA
#print axioms tables_step
#print axioms guarded
#print axioms only_hit
end
end R5IblpHit
