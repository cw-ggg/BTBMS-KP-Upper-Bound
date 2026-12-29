import R4LogicTransfer

/-! Even a variable finite bound on the size of a non-base candidate fails.
No external correctness or well-foundedness is used here. -/
set_option autoImplicit false
namespace R5KLowerGap.Names
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic
variable {U : Type} {V : Relation U} {w z : U} {Q : Declared.Order}

theorem numerals (n : NumberSet V w) : ∃ x : ℕ → U,
    Index.Zero V (x 0) ∧ (∀ i, Mem V (x i) w) ∧ Function.Injective x := by
  obtain ⟨zero,m,e⟩ := n.1
  let D := {y // Mem V y w}
  have existsNext (y : D) : ∃ t : D, Check.Succ V y.val t.val := by
    obtain ⟨t,h,g⟩ := n.2.1 y.val y.property
    exact ⟨⟨t,h⟩,g⟩
  choose next law using existsNext
  let x (i : ℕ) := (next^[i] (⟨zero,m⟩ : D)).val
  have sc (i : ℕ) : Check.Succ V (x i) (x (i+1)) := by
    unfold x; rw [Function.iterate_succ_apply']; exact law _
  have edges (i j : ℕ) (h : i < j) : Mem V (x i) (x j) := by
    induction j with
    | zero => omega
    | succ j ih =>
      apply (sc j _).mpr
      rcases (Nat.le_of_lt_succ h).lt_or_eq with l|rfl
      · exact .inl (ih l)
      exact .inr rfl
  have strict (i : ℕ) : ∀ j ≥ i, ¬Mem V (x j) (x i) := by
    induction i with
    | zero => exact fun _ _ => e _
    | succ i ih =>
      intro j h l
      rcases (sc i _).mp l with s|s
      · exact ih j (by omega) s
      have a := edges i j h
      rw [s] at a
      exact ih _ le_rfl a
  have neq {i j} (h : i < j) (eq : x i = x j) : False := by
    have a := edges i j h
    rw [eq] at a
    exact strict _ _ le_rfl a
  refine ⟨x,e,fun i => (next^[i] (⟨zero,m⟩ : D)).property,?_⟩
  intro i j h
  exact le_antisymm (not_lt.mp (fun k => neq k h.symm)) (not_lt.mp (fun k => neq k h))

def FiniteOff (V : Relation U) (empty : U) :=
  ∀ a, ¬ Mem V empty a → Set.Finite {y | Mem V y a}

theorem separation (n : NumberSet V w) : ∃ empty, Index.Zero V empty ∧
    ∀ s, (∀ y, Mem V y s ↔ Mem V y w ∧ y ≠ empty) →
      ¬ Mem V empty s ∧ Set.Infinite {y | Mem V y s} := by
  obtain ⟨x,e,m,inj⟩ := numerals n
  refine ⟨_,e,fun s h => ⟨fun a => ((h _).mp a).2 rfl,?_⟩⟩
  have inc : Function.Injective (fun i : ℕ => x (i+1)) := inj.comp Nat.succ_injective
  apply (Set.infinite_range_of_injective inc).mono
  rintro _ ⟨i,rfl⟩
  exact (h _).mpr ⟨m _,fun k => Nat.succ_ne_zero i (inj k)⟩

theorem graph (h : R4Logic.root V Q z) : ∃ f, Mem V f z ∧
    (∀ e, Index.Zero V e → ¬ Mem V e f) ∧ Set.Infinite {p | Mem V p f} := by
  obtain ⟨w,_,_,_,_,_,f,mem,n,_,_,g,_⟩ := h
  obtain ⟨x,_,m,inj⟩ := numerals n
  have row (i : ℕ) : ∃ p, Mem V p f ∧ ∃ y, Graph.Pair V p (x i) y := by
    obtain ⟨y,⟨p,k,t⟩,_⟩ := g.2 _ (m i)
    exact ⟨_,k,_,t⟩
  choose p hit y pair using row
  have inc : Function.Injective p := by
    intro i j q
    have a := pair i
    rw [q] at a
    exact inj (a.injective (pair j)).1
  refine ⟨f,mem,?_,(Set.infinite_range_of_injective inc).mono ?_⟩
  · intro e nil k
    obtain ⟨_,_,_,s,_,_,_,eq⟩ := g.1 _ k
    exact nil _ ((eq s).mpr (.inl rfl))
  rintro _ ⟨i,rfl⟩
  exact hit i

theorem noFinite (empty : U) (nil : Index.Zero V empty) (bound : FiniteOff V empty) :
    ¬R4Logic.root V Q z := by
  intro h
  obtain ⟨f,_,ex,inf⟩ := graph h
  exact inf (bound f (ex empty nil))


open Function Formula

def filterZero : Formula := .neg (.eq 0 3)
def takeRest : Formula := .ex 2 (Source.sep filterZero)

theorem fresh : ¬filterZero.free false 2 := by simp [filterZero,Formula.free]
theorem source : Source.Base takeRest := .separate (.neg (.eq _ _)) fresh

theorem notValid (n : NumberSet V w) (bound : ∀ e, Index.Zero V e → FiniteOff V e) :
    ¬Valid V (fun _ => True) takeRest := by
  intro h
  obtain ⟨e,empty,t⟩ := separation n
  let σ (i : ℕ) := if i = 1 then w else e
  obtain ⟨s,m⟩ := (real_select fresh).mp ((Source.sep_real fresh).mp
    (h σ (fun _ _ => False) (fun _ => trivial)))
  have g : ∀ y, Mem V y s ↔ Mem V y w ∧ y ≠ e := by
    intro y
    simpa [filterZero,Formula.Real,σ] using m y
  obtain ⟨out,inf⟩ := t s g
  exact inf (bound _ empty s out)

theorem model (n : NumberSet V w) (h : Schema.Models V Source.theory) :
    ∃ e f, Index.Zero V e ∧ ¬Mem V e f ∧ Set.Infinite {p | Mem V p f} := by
  by_contra! no
  apply notValid n _ (h _ source)
  exact fun e he f hf => no e f he hf

#print axioms graph
#print axioms separation
#print axioms notValid
#print axioms model
#print axioms noFinite
end R5KLowerGap.Names
