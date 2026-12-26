import R5UpperCheckerRename

/-! 真实的 S 与算术基底。Aux 的两个数和两个原式提供公理模式参数。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5UpperChecker
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Formula GapStudy GapStudy.ThreeSort
open GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain (S realOrder)
noncomputable section

abbrev Aux := ℕ × ℕ × Formula × Formula
abbrev Line := Formula × Aux

def shape (p : Formula) :=
  p = .ex 0 (Tagged.tag 0 0) ∨ p = .ex 0 (Tagged.tag 1 0) ∨ p = .ex 0 (Tagged.tag 2 0) ∨
  p = Tagged.extAx 0 ∨ p = Tagged.extAx 1

theorem shape_iff (p : Formula) : shape p ↔ Tagged.Shape p := by
  constructor
  · rintro (rfl|rfl|rfl|rfl|rfl) <;> constructor
  · intro h
    cases h <;> unfold shape <;> tauto

def number (a : Aux) (p : Formula) :=
  let (x,y,b,_) := a
  p = liftFormula (paAt x) ∨ p = liftFormula (inductionOn lessIndex) ∨
    b.arith ∧ ¬b.free true y ∧ p = liftFormula (comprehension x y b)

def sorts (a : Aux) (p : Formula) :=
  let b := low a.2.2.1
  shape p ∨ p = Tagged.ca .num (.low b) ∨ p = Tagged.ca .real (.low b) ∨
    p = Tagged.statement (RealClock.Syntax.axiomFor b) ∨ p = Tagged.statement realOrder

theorem pr_pa : Primrec paAt := Primrec.encode_iff.mp paAt_pr

variable {A : Type} [Primcodable A]

theorem pr_comp {x y : A → ℕ} {p : A → Formula} (a : Primrec x) (b : Primrec y)
    (h : Primrec p) : Primrec (fun i => comprehension (x i) (y i) (p i)) := by
  have m := pr_mem a b
  exact pr_exSet b (pr_neg (pr_ex a (pr_neg (pr_and (pr_imp m h) (pr_imp h m)))))

theorem free_pr {s : A → Bool} {i : A → ℕ} {p : A → Formula} (a : Primrec s)
    (b : Primrec i) (h : Primrec p) : PrimrecPred (fun x => (p x).free (s x) (i x)) :=
  pr_free.comp ((a.pair b).pair h)

macro "leaf_pr" : tactic => `(tactic| with_reducible first
  | apply pr_lift.comp | apply pr_pa.comp | apply pr_arith.comp | apply free_pr
  | apply pr_comp | apply (pr_ca .num).comp | apply (pr_ca .real).comp
  | apply pr_clock_statement.comp | apply pr_numRen | apply pr_setRen | apply pr_taut.comp
  | apply pr_imp | pr_f)

theorem pr_number : PrimrecRel number := by
  change PrimrecPred (fun z : Aux × Formula => number z.1 z.2)
  simp only [number]
  repeat' leaf_pr

theorem pr_sorts : PrimrecRel sorts := by
  change PrimrecPred (fun z : Aux × Formula => sorts z.1 z.2)
  simp only [sorts,shape]
  repeat' leaf_pr

theorem number_iff (p : Formula) : (∃ a, number a p) ↔ p ∈ base := by
  constructor
  · rintro ⟨⟨x,y,b,_⟩,e|e|⟨l,r,e⟩⟩
    · exact ⟨_,Base.number (paAt_range ▸ Set.mem_range_self x),e.symm⟩
    · exact ⟨_,Base.induction,e.symm⟩
    exact ⟨_,Base.comp l r,e.symm⟩
  rintro ⟨q,h,rfl⟩
  change Base paBase q at h
  cases h with
  | number t =>
    rw [← paAt_range] at t
    obtain ⟨x,rfl⟩ := t
    exact ⟨(x,0,.eq 0 0,.eq 0 0),.inl rfl⟩
  | induction => exact ⟨(0,0,.eq 0 0,.eq 0 0),.inr (.inl rfl)⟩
  | @comp b x y l r => exact ⟨(x,y,b,b),.inr (.inr ⟨l,r,rfl⟩)⟩

theorem sorts_iff (p : Formula) : (∃ a, sorts a p) ↔ p ∈ S := by
  constructor
  · rintro ⟨⟨_,_,b,_⟩,h|h|h|h|h⟩
    · exact .inl (.inl (.inl ((shape_iff _).mp h)))
    · exact .inl (.inl (.inr ⟨.num,.leaf (low b),le_rfl,h⟩))
    · exact .inl (.inl (.inr ⟨.real,.leaf (low b),le_rfl,h⟩))
    · exact .inl (.inr ⟨_,h.symm⟩)
    exact .inr h
  rintro (((h|⟨k,q,u,rfl⟩)|⟨b,rfl⟩)|rfl)
  · exact ⟨(0,0,p,p),.inl ((shape_iff _).mpr h)⟩
  · obtain ⟨b,rfl⟩ := q.zero_iff.mp (Nat.eq_zero_of_le_zero u)
    refine ⟨(0,0,put b,put b),?_⟩
    cases k <;> simp [sorts,low_put,Front.full]
  · exact ⟨(0,0,put b,put b),by simp [sorts,low_put]⟩
  exact ⟨(0,0,.eq 0 0,.eq 0 0),by simp [sorts]⟩

def logic (a : Aux) (p : Formula) :=
  let (x,y,b,c) := a
  p.taut ∨ p = Formula.eq x x ∨
    (Ren (Function.update id x y) id b c ∧
      (p = Formula.imp (.eq x y) (.imp b c) ∨ p = Formula.imp c (.ex x b) ∨ p = Formula.imp (.all x b) c)) ∨
    (Ren id (Function.update id x y) b c ∧
      (p = Formula.imp c (.exSet x b) ∨ p = Formula.imp (.allSet x b) c))

theorem pr_logic : PrimrecRel logic := by
  change PrimrecPred (fun z : Aux × Formula => logic z.1 z.2)
  simp only [logic,Formula.all,Formula.allSet]
  repeat' leaf_pr

theorem logic_iff (p : Formula) : (∃ a, logic a p) ↔ Logical p := by
  constructor
  · rintro ⟨⟨x,y,b,c⟩,h|rfl|⟨h,rfl|rfl|rfl⟩|⟨h,rfl|rfl⟩⟩
    · exact .taut h
    · exact .refl _
    · exact .replace h
    · exact .introNum h
    · exact .spec h
    · exact .introSet h
    exact .specSet h
  intro h
  cases h with
  | taut t => exact ⟨(0,0,p,p),.inl t⟩
  | refl x => exact ⟨(x,0,.eq x x,.eq x x),.inr (.inl rfl)⟩
  | @replace x y b c r | @introNum x y b c r | @spec x y b c r
  | @introSet x y b c r | @specSet x y b c r => exact ⟨(x,y,b,c),by simp [logic,r]⟩

end
end R5UpperChecker
