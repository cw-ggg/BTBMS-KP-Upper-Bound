import R5NewSixModel

/-! 同一内部真表的六种固定叶和末句。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
noncomputable section
namespace R5NewClock.Proof.Six
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation
open Second Pool
open R5TranslateEnd (mark env symbols template)
open R5AdmissibleDomain (realOrder)
variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    {D : Basis M} [OrderedBasis D] {W : Scope D} (A : Frame W)
    {B F : Bool → Obj D} {V : Obj D → Obj D → Obj D → Prop} {L : Obj D → Obj D → Prop}
    {g t : Obj D} (P : Pool W B F) (eq : Equations R (domain F) g (atoms R A B F V L) (change B F))
    (T : Tags R A B V t)

include P eq T in
theorem last (fam : ∃ f, A.region t f) (b : ∃ z, mem z (B true))
    {flag : Bool} {d e : M.N}
    (w : Proof.Valid D (domain F) g (R5TranslateEnd.source R flag d e)) :
    Second.Valid (fun k => reach R (symbols d e (num R Raw.fstIndex)
      (num R Raw.sndIndex) (num R Raw.succIndex) k)) (Arithmetic.Reals A.view) (template flag) := by
  let s := symbols d e (num R Raw.fstIndex) (num R Raw.sndIndex) (num R Raw.succIndex)
  let Q := fun k => reach R (s k)
  have small (k : ℕ) (h : k < 5) : env R d e k = num R k := if_pos h
  have run (k i j) : V (natObj D (env R d e (5+k))) (T.N i) (T.N j) ↔ Q k i j := by
    rw [env,if_neg (by omega),Nat.add_sub_cancel_left]
    exact T.run (s k) i j
  have v := interpret R A P eq (env R d e) _ (first (.low (Arithmetic.embed (template flag) id id))) b w
  exact (Arithmetic.low_iff (model A fam Q) (template flag)).mp
    ((statement R A T _ small fam Q run _).mp v)

theorem numeric_code (D : Basis M) (p : Formula) :
    R5TranslateEnd.encode R (num R) p = num R (formulaCode p) := by
  have hp := Grammar.pairLaw R D
  induction p <;> simp only [R5TranslateEnd.encode,formulaCode,neg,ex,
    R5TranslateLeaves.num_pair R hp, *]

omit [LinearOrder M.N] [Zero M.N] in
theorem clock_back {fam : ∃ f, A.region t f}
    (ρ : ThreeSort.Env (Double.restrict A.view (A.region t) fam))
    (v : RealClock.Syntax.clock.eval (restore ρ)) : RealClock.Syntax.clock.eval ρ := by
  refine ⟨(low_restore _ ρ).mpr v.1,?_⟩
  intro z
  apply (low_restore _ (ρ.top z)).mpr
  rw [restore_top ρ z]
  exact v.2 z.val

omit [LinearOrder M.N] [Zero M.N] in
theorem order (H : Ground A.view) {K : Space D} {a : Obj D} (h : Cut.Hull A H K a t)
    (fam : ∃ f, A.region t f) (ρ : ThreeSort.Env (Double.restrict A.view (A.region t) fam)) :
    realOrder.eval ρ := by
  obtain ⟨E,I,full,c⟩ := h.designated
  have k := ((h.absolute I E).mp c).2.2
  intro v
  obtain ⟨u,z⟩ := (GapNext.Weak.Syntax.tags H (restore ρ)).mp ((low_restore _ ρ).mp v.1)
  apply v.2
  rw [Full.exF_eval]
  refine ⟨⟨E,c.2.1⟩,?_⟩
  rw [Full.exF_eval]
  refine ⟨⟨I,c.1⟩,full,?_⟩
  apply clock_back A
  rw [restore_top,restore_top]
  exact (RealClock.Syntax.clock_eval H (((restore ρ).top E).top I) u z).mpr k

theorem shape_first {p : Formula} (h : Tagged.Shape p) : p.firstOrder := by
  cases h <;> simp [Tagged.extAx,Tagged.tag,Formula.firstOrder,Formula.imp,Formula.all]

include T in
theorem standard (k : ℕ) (i j : M.N) :
    V (natObj D (num R (5+k))) (T.N i) (T.N j) ↔ M.pred k i j := by
  rw [Nat.add_comm]
  exact (T.run (num R k) i j).trans (R5TranslateEval.agrees R (Grammar.pairLaw R D) k i j)

include P eq T in
theorem fixed (H : Ground A.view) {K : Space D} {a : Obj D} (h : Cut.Hull A H K a t)
    {p : M.N} (w : R5TranslateSorts.Six R p) : Proof.Valid D (domain F) g p := by
  obtain ⟨q,z,rfl⟩ := w
  rw [← numeric_code R D]
  have fam : ∃ f, A.region t f := by
    obtain ⟨E,I,_,c⟩ := h.designated
    exact ⟨I,c.1⟩
  have small : ∀ k, k < 5 → num R k = num R k := fun _ _ => rfl
  rcases z with z|rfl
  · have l := (R5UpperChecker.shape_iff q).mp z
    letI : Nonempty (Person B) := ⟨⟨_,T.num_in R.zero⟩⟩
    refine realize R A P eq _ q (shape_first l) ?_
    exact (Tagged.shape_iff ⟨fun _ => False,trivial⟩).mpr (sorted R A T _ small fam) q l
  exact realize R A P eq _ _ (first realOrder)
    ((statement R A T _ small fam M.pred (standard R A T) realOrder).mpr (order A H h fam))

end R5NewClock.Proof.Six
