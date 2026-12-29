import R5KFairRegularMove
import R5KFairRegularModel
/-! Exclusion of the original traces for arbitrary first-order truth. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairRegular
open R5KFairCompile hiding member
open Function R5KLogic R5KLowerGap R5KFairFamilies
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KLowerRestart.FairRun (X graph)

variable {α : Type} {w v : World} {σ : α → Obj} {o : OrderD} {ρ : Valuation}
  {k L i : ℕ} {Q : Declared.Order} {A : N α} {p : Formula}

theorem some_name {r : ℕ} (h : Pay w r) : w.S.Nonempty := by
  obtain ⟨x,m,_⟩ := h; exact ⟨x,m⟩

namespace Columns
variable (c : Columns)

theorem exclude_all (a : Ready w σ) (non : w.S.Nonempty) (h : N.Holds c.ambient σ A) :
    ¬Trace c.B o ρ L k w (A.map σ) := by
  induction k generalizing α w with
  | zero => simp [Trace]
  | succ k ih =>
    intro trc
    cases A with
    | atom s e x y =>
      rw [N.map] at trc
      cases e <;> cases s
      · obtain ⟨_,_,t,_,_,p⟩ := trc; exact (transfer _ (c.moved t a _)).mp h p
      · obtain ⟨_,_,t,p⟩ := trc; exact p ((transfer _ (c.moved t.toKeep a _)).mp h)
      · rw [Trace] at trc; exact h trc
      rw [Trace] at trc; exact trc h
    | bin s D C =>
      have next {Z : N α} (hold : N.Holds c.ambient σ Z) {u : World} {g : X → X}
          (t : Step o ρ w u L k g) : ¬Trace c.B o ρ L k u ((Z.map σ).map (shift g)) := by
        rw [N.map_map]
        exact ih (shift_ready a t.toKeep) (some_name t.paid) ((transfer _ (c.moved t.toKeep a _)).mp hold)
      rw [N.map] at trc
      cases s
      · rw [Trace] at trc
        change N.Holds c.ambient σ D ∨ N.Holds c.ambient σ C at h
        rcases h with h|h
        · obtain ⟨_,_,t,p⟩ := trc _ (.inl rfl); exact next h t p
        obtain ⟨_,_,t,p⟩ := trc _ (.inr rfl); exact next h t p
      obtain ⟨_,_,t,p|p⟩ := trc
      · exact next h.1 t p
      exact next h.2 t p
    | quant s P =>
      rw [N.map] at trc
      cases s
      · obtain ⟨_,_,z,t,r,p⟩ := trc
        rw [N.map_map,Option.map_comp_map,← extend_inst] at p
        have all := (transfer _ (c.moved t.toKeep a _)).mp h
        exact ih (extend_ready (shift_ready a t.toKeep) r) (some_name t.paid) (all z) p
      obtain ⟨x,b⟩ := h
      have same : Match c (N.quant true P).params σ σ := ⟨fun _ _ _ => rfl,fun _ _ _ _ => Iff.rfl⟩
      obtain ⟨y,j,m⟩ := same.more (c.rich non) a x P.params (fun _ => (N.mem_quant ..).mpr)
      have eq := (transfer _ m).mp b
      rw [Trace] at trc
      obtain ⟨_,_,t,p⟩ := trc y j
      rw [← extend_inst,N.map_map] at p
      have r := extend_ready a j
      exact ih (shift_ready r t.toKeep) (some_name t.paid) ((transfer _ (c.moved t.toKeep r _)).mp eq) p

theorem closed_all (a : Ready w σ) (h : N.Holds c.ambient σ A)
    (l : Lose o ρ w) (pay : Pay w (bank L k)) (d : A.depth ≤ L) (b : A.depth < k) :
    ¬No c.B o ρ w (A.map σ) := fun n =>
  c.exclude_all a (some_name pay) h (track A l pay d b a n)

theorem no_neg (σ : ℕ → Obj) (h : N.Holds c.ambient σ (tr id true p))
    (a : Ready w σ) (l : Lose o ρ w) (pay : Pay w (bank L k)) (d : size p ≤ L) (b : size p < k) :
    ¬No c.B o ρ w (tr σ true p) := by
  simpa only [tr_map,comp_id] using c.closed_all a h l pay d b

theorem decide_ready (c : Columns) (l : Lose o ρ w) (pay : Pay w (bank L (k+1))) (d : A.depth ≤ L)
    (b : A.depth < k) (a : Ready w σ) :
    ∃ v g, Step o ρ w v L k g ∧
      (Yes c.B o ρ v (A.map (shift g ∘ σ)) ↔ N.Holds c.ambient σ A) ∧
      (No c.B o ρ v (A.map (shift g ∘ σ)) ↔ ¬N.Holds c.ambient σ A) := by
  obtain ⟨v,g,j,h⟩ := decideN c.B l pay (A := A.map σ) (by rw [N.depth_map]; exact d)
  rw [N.map_map] at h
  have left (t : N.Holds c.ambient σ A) := c.closed_all (shift_ready a j.toKeep)
    ((transfer A (c.moved j.toKeep a _)).mp t) j.lose j.paid d b
  have right (n : ¬N.Holds c.ambient σ A) : ¬Yes c.B o ρ v (A.map (shift g ∘ σ)) := by
    have m := (N.holds_dual _ A).mpr n
    have u := c.closed_all (shift_ready a j.toKeep) ((transfer _ (c.moved j.toKeep a _)).mp m)
      j.lose j.paid (by rw [N.depth_dual]; exact d) (by rw [N.depth_dual]; exact b)
    rwa [No,N.map_dual,N.dual_dual] at u
  refine ⟨v,g,j,?_⟩
  exact ⟨⟨fun y => Classical.byContradiction fun n => right n y,fun t => h.resolve_right (left t)⟩,
    ⟨fun n t => left t n,fun t => h.resolve_left (right t)⟩⟩

end Columns

theorem foundation_mat (m : Matrix false p) : Matrix false (Schema.foundation p) := by
  unfold Schema.foundation Formula.imp Formula.all
  repeat' first | exact m | exact Matrix.mem .. | exact Matrix.eq .. | apply Matrix.neg |
    apply Matrix.both | apply Matrix.exists' _ rfl

namespace Columns
variable (c : Columns)

theorem induction_closed (σ : ℕ → Obj) (m : Matrix false p) (fr : ¬p.free false 1)
    (a : Ready w σ) (l : Lose o ρ w) (pay : Pay w (bank L k)) (d : size (Schema.foundation p) ≤ L)
    (b : size (Schema.foundation p) < k) : ¬No c.B o ρ w (tr σ true (Schema.foundation p)) := by
  apply c.no_neg σ _ a l pay d b
  rw [tr_real (foundation_mat m) _ _ (fun _ _ => False),Schema.foundation_real m fr]
  exact fun step x => c.well.induction x step

end Columns

def family : Columns := ⟨member,closed⟩
abbrev E := family.E
abbrev ambient := family.ambient
abbrev B := family.B

end R5KFairRegular
