import R5TRClockBase

/-! A uniform class of projections closed under taking any column.
The parameter is itself a real. The identity is the diagonal relation. -/
set_option autoImplicit false
namespace R5TRPropagate
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local R5TRClock R5AdmissibleDomain
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} (G : Ground M)

def bit (p x : M.R) (i : M.N) := ∃ j, M.lower j (G.col p i) ∧ M.lower j x

theorem bitLow {X : Type} {Γ : Ctx M X} {p x : X → M.R} {i : X → M.N}
    (a : Real Γ p) (b : Real Γ x) (c : Local.Num Γ i) :
    Simple Γ (fun z => bit G (p z) (x z) (i z)) :=
  exN fun _ l _ u => ((num u).mem (G.col_def (a.comp l) (c.comp l))).and
    ((num u).mem (b.comp l))

def project (p x : M.R) := ((bitLow G (Real.const p) (Real.const x)
    (num (numId M))).realizeN G.low).choose

theorem readBit (p x : M.R) (i : M.N) : M.lower i (project G p x) ↔ bit G p x i :=
  ((bitLow G (Real.const p) (Real.const x) (num (numId M))).realizeN G.low).choose_spec _

theorem projectLow {X : Type} {Γ : Ctx M X} {p x : X → M.R}
    (a : Real Γ p) (b : Real Γ x) : Real Γ (fun z => project G (p z) (x z)) := by
  constructor
  intro _ _ π m r h
  refine (allN (R:=fun w i => bit G (p (π w)) (x (π w)) i ↔ M.lower i (r w)) ?_).congr ?_
  · intro _ _ _ k _ t
    exact (bitLow G (a.comp (m.trans k)) (b.comp (m.trans k)) (num t)).iff
      (Simple.mem t (k.real h))
  exact fun w => ⟨fun y => M.real_ext fun i => (readBit G _ _ i).trans (y i),
    fun e i => by rw [←e]; exact (readBit G _ _ i).symm⟩

theorem identity : ∃ p, ∀ x, project G p x = x := by
  obtain ⟨p,d⟩ := G.of_bits (P:=fun i j => i = j) (fun a b => Simple.eq a b)
  refine ⟨p,fun x => M.real_ext fun i => (readBit G p x i).trans ?_⟩
  simp [bit,d]

theorem column (p : M.R) (i : M.N) : ∃ f, ∀ x, project G f x = G.col (project G p x) i := by
  obtain ⟨f,d⟩ := G.of_bits (P:=fun j k => M.lower k (G.col p (G.pack i j)))
    (fun t u => (num u).mem (G.col_def (Real.const _) ((Local.Num.const _).pair G (num t))))
  refine ⟨f,fun x => M.real_ext fun j => ?_⟩
  rw [readBit,G.col_mem,readBit]
  simp only [bit,d]

/-- An order of all real codes, before any projection. -/
theorem whole (w : HasW G) : ∃ A : Axis M, Paid A ∧ ∀ x, A.has x := by
  obtain ⟨E,I,u,t⟩ := w
  exact ⟨⟨fun x => M.upper x I,G.edge E⟩,
    ⟨⟨fun a => Simple.elem a (Term.const _),fun a b => G.edge_def (Term.const _) a b⟩,
      ⟨t.1,t.2.1,t.2.2.1⟩,t.2.2.2⟩,u⟩

def onto (A : Axis M) (s : M.R) := ∃ p, ∀ y, ∃ x, A.lt x s ∧ project G p x = y

theorem ontoLow {A : Axis M} (a : Paid A) : Unary (M:=M) (onto G A) := by
  intro _ _ _ t
  refine exR ?_
  intro _ _ _ k _ b
  refine allR ?_
  intro _ _ _ l _ c
  refine exR ?_
  intro _ _ _ d _ u
  exact (a.low.lt u ((k.trans (l.trans d)).real t)).and
    ((projectLow G (real ((l.trans d).real b)) (real u)).eq (real (d.real c)))

structure Window (G : Ground M) where
  order : Axis M
  paid : Paid order
  map : M.R
  covers : ∀ y, ∃ x, order.has x ∧ project G map x = y
  short : ∀ s, order.has s → ¬onto G order s

theorem window (w : HasW G) : Nonempty (Window G) := by
  obtain ⟨A,a,h⟩ := whole G w
  by_cases yes : ∃ s, onto G A s
  · obtain ⟨s,m⟩ := yes
    obtain ⟨D,d⟩ := unary_family G.low (ontoLow G a)
    obtain ⟨z,_,r,u⟩ := a.wf D ⟨s,h s,(d s).mpr m⟩
    obtain ⟨p,g⟩ := (d z).mp r
    refine ⟨⟨R5TRClock.filter A (fun x => A.lt x z),
      a.filter G (fun x => a.low.lt x (Term.const _)),p,?_,?_⟩⟩
    · intro y
      obtain ⟨x,t,e⟩ := g y
      exact ⟨x,⟨h x,t⟩,e⟩
    exact fun x b e => u _ (h x) b.2 ((d x).mpr e)
  obtain ⟨p,v⟩ := identity G
  exact ⟨⟨A,a,p,fun y => ⟨y,h y,v y⟩,fun s _ e => yes ⟨s,e⟩⟩⟩

end
end R5TRPropagate
