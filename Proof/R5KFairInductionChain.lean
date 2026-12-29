import R5KFairInductionStep

/-! Simultaneous negative labels on every finite descent. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairInduction
open R5KFairCompile hiding member
open Function R5KLogic R5KLowerGap R5KFairAxioms
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KLowerRestart.FairRun (X graph)
variable {w v : World} {o : OrderD} {ρ : Valuation} {k L i : ℕ} {τ : ℕ → Obj}
  {Q : Declared.Order} {F : Set Formula} {q : Formula} {x : Obj}

/-- Length counts membership edges. The current endpoint is the last object. -/
inductive Spine (o : OrderD) (ρ : Valuation) (w : World) (τ : ℕ → Obj) (q : Formula) :
    ℕ → Obj → Prop where
  | start {x : Obj} : Avail w x → Counter o ρ w τ q x → Spine o ρ w τ q 0 x
  | more {n : ℕ} {x y : Obj} : Spine o ρ w τ q n x → member y x → Counter o ρ w τ q y →
      Spine o ρ w τ q (n+1) y

variable {n : ℕ}

theorem Spine.last (h : Spine o ρ w τ q n x) : Avail w x ∧ Counter o ρ w τ q x := by
  induction h with
  | start a m => exact ⟨a,m⟩
  | more _ m e ih => exact ⟨R5KFairAxioms.down ih.1 m,e⟩

theorem Spine.move {f : X → X} (h : Spine o ρ w τ q n x) (t : Step o ρ w v L k f)
    (d : size q ≤ L) : Spine o ρ v (shift f ∘ τ) q n (shift f x) := by
  induction h with
  | start a m => exact .start (available t.toKeep a) (keep_counter t d m)
  | more p l e ih =>
    have r := p.last.1
    exact .more ih ((stable t.toKeep (R5KFairAxioms.down r l) r).mpr l) (keep_counter t d e)

def Walk (o : OrderD) (ρ : Valuation) (Q : Declared.Order) (i L k : ℕ) (q : Formula) (n : ℕ) :=
  ∃ w τ x, Core body o ρ Q i L w ∧ Pay w (bank L k) ∧ Ready w τ ∧
    Deny o ρ w τ (Schema.foundation q) ∧ Spine o ρ w τ q n x

theorem grow (d : size (Schema.foundation q) ≤ L) (fr : ¬q.free false 1)
    (s : Walk o ρ Q i L (k+5) q n) : Walk o ρ Q i L k q (n+1) := by
  obtain ⟨w,τ,x,z,p,a,h,b⟩ := s
  have small : size q ≤ L := by rw [cost] at d; omega
  obtain ⟨_,_,_,_,_,_,t,r,j,e⟩ := to_pred z.lose p b.last.1 d fr b.last.2 h
  have c := ((b.move t small).move r small).move j small
  obtain ⟨_,_,_,_,_,l,m,_,g,y⟩ := from_pred j.lose j.paid c.last.1 (by rw [cost] at d; omega) fr e
  exact ⟨_,_,_,((((z.move t).move r).move j).move l).move m,m.paid,
    shift_ready (shift_ready (shift_ready (shift_ready (shift_ready a t.toKeep) r.toKeep)
      j.toKeep) l.toKeep) m.toKeep,
    keep_no m d (keep_no l d (keep_no j d (keep_no r d (keep_no t d h)))),
    .more ((c.move l small).move m small) g y⟩

theorem walk (a : Ready w τ) (z : Core body o ρ Q i L w) (pay : Pay w (bank L (k+5*n+2)))
    (d : size (Schema.foundation q) ≤ L) (fr : ¬q.free false 1)
    (h : Deny o ρ w τ (Schema.foundation q)) : Walk o ρ Q i L k q n := by
  induction n generalizing k with
  | zero =>
    obtain ⟨_,_,_,c,p,r,u,g,b⟩ := start_counter a z pay d h
    exact ⟨_,_,_,c,p,r,g,.start u b⟩
  | succ n ih =>
    rw [show k+5*(n+1)+2 = k+5+5*n+2 by omega] at pay
    exact grow d fr (ih pay)

/-- A vacuous induction variable is harmless even with unrestricted internal quantifiers. -/
theorem constant_closed (a : Ready w τ) (z : Core body o ρ Q i L w) (pay : Pay w (bank L 7))
    (d : size (Schema.foundation q) ≤ L) (fr : ¬q.free false 1) (unused : ¬q.free false 0) :
    ¬Deny o ρ w τ (Schema.foundation q) := by
  intro h
  obtain ⟨_,σ,x,c,p,_,_,g,b⟩ := start_counter a z pay d h
  have alt : tr (update σ 0 x) true q = tr (update σ 0 (num 0)) true q := by
    apply tr_congr
    intro i e
    have ne : i ≠ 0 := fun r => unused (r ▸ e)
    rw [update_of_ne ne,update_of_ne ne]
  rw [Counter,Deny,alt] at b
  obtain ⟨_,_,_,_,_,_,_,_,j,e⟩ := to_pred c.lose p (num_avail _ 0) d fr b g
  simp only [num_fixed] at e
  obtain ⟨_,_,_,_,_,_,_,_,l,_⟩ := from_pred j.lose j.paid (num_avail _ 0)
    (by rw [cost] at d; omega) fr e
  simp only [num_fixed,num_mem,not_lt_zero,false_and,exists_false] at l

end R5KFairInduction
