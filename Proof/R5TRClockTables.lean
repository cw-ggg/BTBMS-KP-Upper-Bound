import R5TRClockChoice

/-! The earlier family parameters are finitely many in the metatheory.
The formula reading the k-th one needs no family quantifier. -/
set_option autoImplicit false
namespace R5TRClock
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local R5AdmissibleDomain
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} (G : Ground M)

def address : ℕ → M.R → M.R :=
  Nat.rec (motive:=fun _ => M.R → M.R) (G.pair (G.numeral G.zero))
    (fun _ prev x => embed G (prev x))

theorem addressLow (k : ℕ) {X : Type} {Γ : Ctx M X} {x : X → M.R}
    (a : Real Γ x) : Real Γ (fun w => address G k (x w)) := by
  induction k with
  | zero => exact (Real.const _).pair G a
  | succ k ih => exact (Real.const _).pair G ih

def Stores (S : List M.F) (D : M.F) := ∀ k (h : k < S.length) x,
  M.upper (address G k x) D ↔ M.upper x S[k]

theorem pack (S : List M.F) : ∃ D, Stores G S D := by
  induction S with
  | nil =>
    obtain ⟨F⟩ := M.fam
    exact ⟨F,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | cons F S ih =>
    obtain ⟨D,d⟩ := ih
    let atF := fun (_ : M.F) (_ : M.R) x => M.upper x F
    let atD := fun (_ : M.F) (_ : M.R) x => M.upper x D
    have a : Lower (M:=M) atF := fun _ _ t => Simple.elem t (Term.const _)
    have b : Lower (M:=M) atD := fun _ _ t => Simple.elem t (Term.const _)
    let x₀ := G.numeral G.zero
    obtain ⟨E,e⟩ := unary_family G.low (P:=fields G atF atD D x₀)
      (fun t => fieldsLow G a b (Term.const _) (Term.const _) t)
    refine ⟨E,?_⟩
    rintro (_|k) h x
    · exact (e _).trans (fieldsRead G D x₀ x).1
    exact (e _).trans (((fieldsRead G D x₀ _).2).trans (d k (Nat.lt_of_succ_lt_succ h) x))

/-- Actual grade recursion using the packed earlier tables, restricted
past and a dynamically specified pool. The auxiliary row is free to
compute the other fields of the cell. -/
theorem build (sch : RealClock.Scheme G) (w : HasW G)
    (s : Stage G) {names tie : Axis M} (a : Paid s.colors) (n : Paid names) (t : Paid tie)
    {T : Rows G} (h : T.FiniteRows) (p : Passage T)
    (U : M.F → Input M) (R : M.F → M.F → M.R → M.R → Prop)
    (d : ∀ D, Lower (M:=M) (R D)) :
    ∃ D F, Stores G s.tables D ∧ Paid (sum G s.colors T.colors) ∧
      Chart G (schedule G s.colors T.colors names) (fields G (R D) (answer G tie (U D))) F ∧
      ∀ i, (schedule G s.colors T.colors names).has i →
        ∃ H, Earlier G (schedule G s.colors T.colors names) F i H ∧
          (∀ x, G.edge F i (address G 0 x) ↔ R D H i x) ∧
          (∀ q, G.edge F i (embed G (embed G q)) ↔ Chosen G tie ((U D).pool H i) q) ∧
          ((∀ x, ((U D).pool H i).has x → tie.has x) →
            (Bad G ((U D).pool H i) ↔ ∃! q, G.edge F i (embed G (embed G q)))) := by
  obtain ⟨D,v⟩ := pack G s.tables
  obtain ⟨b,_,F,c⟩ := oneGrade sch w a n h p (fieldsLow G (d D) (answerLow G _ (U D) t))
  refine ⟨D,F,v,b,c,fun i j => ?_⟩
  obtain ⟨H,l,k⟩ := c i j
  have r (q) : G.edge F i (embed G (embed G q)) ↔ answer G tie (U D) H i (embed G q) :=
    (k _).trans (fieldsRead G H i _).2
  refine ⟨H,l,fun x => (k _).trans (fieldsRead G H i _).1,
    fun q => (r q).trans (fieldsRead G H i _).2,fun sub => ?_⟩
  simp only [r]
  exact (answerSpec G tie (U D) t H i sub).2
end
end R5TRClock
