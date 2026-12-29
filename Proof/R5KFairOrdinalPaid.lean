import R5KFairOrdinalCollect
set_option autoImplicit false
noncomputable section
namespace R5KFairOrdinal
open Function R5KFairCompile R5KLogic R5KLowerGap
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KFairRegular (Columns)
open R5KFairFamilies (Ready)
open R5KLowerRestart.FairRun (X)

open R5KFairParameters.Conflict (request request_read RowOf)
open R5KFairRegular (matrix collect_mat)
open R5KFairRegular (some_name)
variable {α : Type} {w : World} {o : OrderD} {ρ : Valuation} {k i L : ℕ} {Q : Declared.Order}
  {q p : Formula} {σ : ℕ → U} {τ : ℕ → Obj} {A : R5KLogic.N α}

def Selects (τ : ℕ → Obj) (q : Formula) (g : Obj → U) :=
  ∀ x, E x (τ 2) → TrueAt (update (update τ 0 x) 1 (atom (g x))) q

def Range (τ : ℕ → Obj) (g : Obj → U) := (dec ∘ g) '' {x | E x (τ 2)}

theorem actual_criterion (m : Matrix true q) (fr : ¬q.free false 3) : TrueAt τ (Schema.collect q) ↔
    ((∀ x, E x (τ 2) → ∃ y, TrueAt (update (update τ 0 x) 1 y) q) →
      ∃ g, Selects τ q g ∧ Slim (Range τ g)) := by
  rw [TrueAt,Schema.collect_real m fr]
  constructor
  · intro h j; obtain ⟨z,t⟩ := h j
    choose! g a b using t
    refine ⟨Prod.fst ∘ g,fun x l => ?_,(decode z.1).thin.sub ?_⟩
    · rw [comp_apply,atom_fst (readback.mp (a x l)).1]; exact b x l
    rintro _ ⟨x,l,rfl⟩; exact (readback.mp (a x l)).2.2
  intro h j; obtain ⟨g,t,r⟩ := h j; obtain ⟨z,s⟩ := r.cover
  exact ⟨atom z,fun x l => ⟨_,(read_atom _ _).mpr (s (g x) ⟨x,l,rfl⟩),t x l⟩⟩

theorem Gap.ambient_failure (g : Gap σ q) (m : Matrix true q) (fr : ¬q.free false 3) :
    ¬TrueAt (out σ) (Schema.collect q) := by
  intro t
  have e (x y : U) := small_same m (update (update σ 0 x) 1 y)
  simp only [Actual,out,comp_update] at e
  obtain ⟨u,h,j⟩ := (actual_criterion m fr).mp t (by
    intro x a
    obtain ⟨y,k⟩ := g.1 x.1 (readback.mp a).2.2
    exact ⟨atom y,by simpa only [atom_fst (readback.mp a).1,out] using (e _ _).mpr k⟩)
  apply (gap_characterization.mp g).2 (u ∘ atom) (fun x r => (e _ _).mp (h _ ((read_atom _ _).mpr r)))
  apply j.sub; rintro _ ⟨x,a,rfl⟩; exact ⟨atom x,(read_atom _ _).mpr a,rfl⟩

theorem decide_fixed (l : Lose o ρ w) (pay : Pay w (bank L (k+1))) (d : A.depth ≤ L)
    (b : A.depth < k) (τ : α → U) :
    ∃ v g, Step o ρ w v L k g ∧
      (Yes B o ρ v (A.map (out τ)) ↔ N.Holds ambient (out τ) A) ∧
      (No B o ρ v (A.map (out τ)) ↔ ¬N.Holds ambient (out τ) A) := by
  simpa only [fixed_out] using cols.decide_ready (A := A) l pay d b (ready w τ)

theorem paid_gap (g : Gap σ q) (m : Matrix true q) (fr : ¬q.free false 3)
    (l : Lose o ρ w) (pay : Pay w (bank L (k+1))) (d : size (Schema.collect q) ≤ L)
    (b : size (Schema.collect q) < k) :
    ∃ v f, Step o ρ w v L k f ∧ No B o ρ v (tr (out σ) true (Schema.collect q)) ∧
      Trace B o ρ L k v (tr (out σ) true (Schema.collect q)) := by
  let A := R5KLogic.tr id true (Schema.collect q)
  obtain ⟨v,f,t,_,e⟩ := decide_fixed l pay (A := A) d b σ
  have n : No B o ρ v (A.map (out σ)) := by
    apply e.mpr
    unfold A; rw [tr_real (collect_mat m) _ _ (fun _ _ => False),comp_id]
    exact g.ambient_failure m fr
  have r := track A t.lose t.paid d b (ready v σ) n
  simp only [A,tr_map,comp_id] at n r
  exact ⟨v,f,t,n,r⟩

theorem no_bad (s : Source.Base p) (h : TrueAt τ p) (a : Ready w τ)
    (l : Lose o ρ w) (pay : Pay w (bank L k)) (d : size p ≤ L) (b : size p < k) :
    ¬No B o ρ w (tr τ true p) ∧ ¬Trace B o ρ L k w (tr τ true p) := by
  have j : N.Holds ambient τ (tr id true p) := by
    rw [tr_real (matrix s) _ _ (fun _ _ => False),comp_id]; exact h
  refine ⟨cols.no_neg _ j a l pay d b,?_⟩
  simpa only [tr_map,comp_id] using cols.exclude_all (o := o) (ρ := ρ) (k := k) (L := L) a (some_name pay) j

theorem paid (s : Source.Base p) (h : TrueAt τ p) (a : Ready w τ)
    (z : Core B o ρ Q i L w) (pay : Pay w (bank L (k+1))) (d : size p ≤ L) (b : size p < k) :
    ∃ v f, Step o ρ w v L k f ∧ Core B o ρ Q i L v ∧ Pay v (bank L k) ∧
      Yes B o ρ v (tr (shift f ∘ τ) true p) ∧ ¬No B o ρ v (tr (shift f ∘ τ) true p) := by
  obtain ⟨v,f,j,y,n⟩ := cols.decide_ready z.lose pay (A := tr id true p) d b a
  have t : N.Holds ambient τ (tr id true p) := by
    rw [tr_real (matrix s) _ _ (fun _ _ => False),comp_id]; exact h
  rw [tr_map,comp_id] at y n
  exact ⟨v,f,j,z.move j,j.paid,y.mpr t,fun e => n.mp e t⟩

theorem request_paid (a : Ready w τ) (z : Core B o ρ Q i L w) (pay : Pay w (bank L (k+1)))
    (d : 20 ≤ L) (b : 20 < k) :
    ∃ v f, Step o ρ w v L k f ∧ Core B o ρ Q i L v ∧ Pay v (bank L k) ∧
      Yes B o ρ v (tr (shift f ∘ τ) true (Schema.collect request)) ∧
      ¬No B o ρ v (tr (shift f ∘ τ) true (Schema.collect request)) :=
  paid R5KFairParameters.Conflict.source (request_actual τ) a z pay d b

theorem induction_actual (τ : ℕ → Obj) (m : Matrix false p) (f : ¬p.free false 1) :
    TrueAt τ (Schema.foundation p) := by
  rw [TrueAt,Schema.foundation_real m f]; exact fun step x => cols.well.induction x step

theorem induction_paid (a : Ready w τ) (m : Matrix false p) (fr : ¬p.free false 1)
    (z : Core B o ρ Q i L w) (pay : Pay w (bank L (k+1))) (d : size (Schema.foundation p) ≤ L)
    (b : size (Schema.foundation p) < k) :
    ∃ v f, Step o ρ w v L k f ∧ Core B o ρ Q i L v ∧ Pay v (bank L k) ∧
      Yes B o ρ v (tr (shift f ∘ τ) true (Schema.foundation p)) ∧
      ¬No B o ρ v (tr (shift f ∘ τ) true (Schema.foundation p)) :=
  paid (.induction m fr) (induction_actual _ m fr) a z pay d b

end R5KFairOrdinal
