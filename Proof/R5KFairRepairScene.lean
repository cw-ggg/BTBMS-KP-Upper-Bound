import R5KFairRepairReplay
import R5KFairBoundary
set_option autoImplicit false
noncomputable section
namespace R5KFairRepair
open Function R5KFairCompile R5KLogic R5KLowerGap R5KFairMobilePairs R5KFairCutTrace
open R5KFairMobile (Point Pairs om)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KFairAudit R5KFairSimultaneous
open R5KFairSelect (Actual Ceiling Pass join)
open R5KFairSpan (Charged Persistent Threshold)
open R5KFairBoundary.Fold (Flat)
open R5KFairMobileUnion (minimize_pass)
open R5KWorlds (rank)
open R5KFairLevels (O)
variable {F : Set Formula} {o : OrderD} {Q : Declared.Order} {ρ : Valuation}
  {v w : World} {i L m n : ℕ} {d : Tree F false true [goal Q]} {μ : ℕ → O}
local notation "fee" => R5KFairEscape.reserve

theorem charge (j : Scene o ρ Q i L m v) : Charged o (fee L m) Q i := by
  have a := j.same.common.2 emptyB
  exact ⟨ρ,v,⟨a.lose,le_rfl,a.num,a.bad⟩,j.floor.paid⟩

theorem flat_scene (b : R5KFairCompile.width Q m ≤ L) (h : Charged o (fee L m + 1) Q i) :
    ∃ ρ v, Flat Q i ρ ∧ Scene o ρ Q i L m v := by
  obtain ⟨ρ,w,t,z,p⟩ := R5KFairBoundary.Fold.flatten h
  have c : Core emptyB o ρ Q i L w := ⟨z.lose,by unfold R5KFairCompile.width at b; omega,z.num,z.bad⟩
  obtain ⟨u,k,_,r⟩ := fresh p (Nat.lt_succ_self _)
  obtain ⟨v,g,s,low⟩ := minimize_pass (c.lose.down r.lt.le r.same) r.paid
  have st : Step o ρ w v L (fuel L m+7) (g ∘ k) :=
    ⟨chain (reduceKeep r.toKeep (by unfold R5KFairEscape.reserve bank; omega)) s.toKeep le_rfl,s.lose,s.paid.lower (by unfold R5KFairEscape.reserve bank; omega)⟩
  have a : bank L (L+1) ≤ fee L m := by unfold R5KFairEscape.reserve bank fuel; omega
  have room : bank L 0 ≤ fee L m := by unfold R5KFairEscape.reserve bank; omega
  exact ⟨ρ,v,t,⟨⟨s.paid.lower (by unfold R5KFairEscape.reserve bank; omega),fun B => switch B (c.move st)⟩,
    (R5KFairMobileUnion.install r a).move s.toKeep room,b⟩,low,(install r a).move s.toKeep room⟩

/-- Flatness permits late insertion of a finite batch while retaining *the floor*. -/
theorem extend_scene (j : Scene o ρ Q i L m v) (t : Flat Q i ρ) (S : Finset ℕ)
    (sub : R5KFairBoundary.Tail Q i S) {a : ℕ} (mem : a ∈ S) :
    Scene o ρ Q a L m (R5KFairBoundary.Fold.extend v S) := by
  let u := R5KFairBoundary.Fold.extend v S
  have loss : Lose o ρ u := by
    have c := j.same.common.2 emptyB
    exact (R5KFairBoundary.Fold.install ⟨c.lose,le_rfl,c.num,c.bad⟩ t S sub).lose
  have k : Pass o ρ v u (fee L m) id :=
    ⟨⟨⟨fun h => h.1,fun _ _ h => h,fun _ => le_rfl,Finset.subset_union_left,le_rfl,
      fun _ _ _ h => h⟩,fun _ _ _ h => h⟩,loss,j.floor.paid⟩
  have e := j.same.move k (by unfold R5KFairEscape.reserve bank; omega)
  exact ⟨⟨⟨e.common.1,fun C => R5KFairBoundary.remark (e.common.2 C) (Finset.mem_union_right _ mem)⟩,
    e.diagram,e.width⟩,⟨loss,k.paid,fun _ _ h => j.floor.least _ _ (join k h)⟩,
    j.diagram.move k.toKeep (by unfold R5KFairEscape.reserve bank; omega)⟩

theorem encounter_iff (ht : d.height+1 < m) (cut : d.cuts < m) : Encounter o d m L ↔
    ∃ ρ i v, Scene o ρ Q i L m v := by
  constructor
  · rintro ⟨ρ,i,v,_,_,j,_⟩; exact ⟨ρ,i,v,j⟩
  rintro ⟨ρ,i,v,j⟩
  obtain ⟨s,η,z⟩ := selected d
  exact ⟨ρ,i,v,s,η,j,z,z.run j ht cut⟩

/-- Quantifying over all proof stocks, even empty ones, is harmless. -/
theorem repair_empty : Repair o Q F ↔ ∃ m L, R5KFairCompile.width Q m ≤ L ∧
    ¬∃ ρ i v, Scene o ρ Q i L m v := by
  constructor
  · rintro ⟨m,L,b,a⟩
    refine ⟨m,L,b,?_⟩
    rintro ⟨ρ,i,v,j⟩
    obtain ⟨e,ht,cut,h⟩ := a ρ i v j
    obtain ⟨s,η,z⟩ := selected e
    obtain ⟨actual,⟨p,t,g,f,_,r⟩,_⟩ := z.run j ht cut
    obtain ⟨old,small⟩ := h s η p z.path z.tiny actual t g f
    rcases hard_iff.mp (missing_iff.mpr r) with u|⟨_,q,y,x,l,no,k⟩
    · exact (old_iff.mpr u).2 (old u.1)
    exact k y (wf.irrefl.irrefl y) ((small q y x l no).subset fun _ m => m.1.1)
  rintro ⟨m,L,b,no⟩
  exact ⟨m,L,b,fun ρ i v j => (no ⟨ρ,i,v,j⟩).elim⟩

theorem repair_iff : Repair o Q F ↔ ¬Persistent o Q := by
  rw [repair_empty]
  constructor
  · rintro ⟨m,L,b,no⟩ h
    obtain ⟨i,c⟩ := h (fee L m+1)
    obtain ⟨ρ,v,_,j⟩ := flat_scene b c
    exact no ⟨ρ,i,v,j⟩
  intro h
  unfold Persistent at h; push Not at h
  obtain ⟨n,a⟩ := h
  refine ⟨n,R5KFairCompile.width Q n,le_rfl,?_⟩
  rintro ⟨ρ,i,v,j⟩
  exact a i ((charge j).lower (by unfold R5KFairEscape.reserve bank fuel; omega))

theorem ceiling_iff : Repair o Q F ↔ Ceiling o Q := by
  rw [repair_iff]
  constructor
  · intro h
    unfold Persistent at h; push Not at h
    obtain ⟨k,r⟩ := h
    exact ⟨k,fun ρ i w l p a t => r i ⟨ρ,w,⟨l,le_rfl,a,t⟩,
      (show Pay w (bank 5 k) from p).lower (by unfold bank; omega)⟩⟩
  rintro ⟨k,r⟩ h
  obtain ⟨i,ρ,w,c,p⟩ := h (bank 5 k)
  exact r ρ i w c.lose p c.num c.bad

open Ordinal
open R5KFairBoundary (peak mass_big)

theorem original_iff (a : Threshold o μ) : Repair o Q F ↔ Q.otp < peak μ := by
  rw [repair_iff,a.persistent,not_le]
  refine ⟨fun h => Q.bound.trans_lt h,fun h => (R5KFairLevels.padding Q).trans_lt ?_⟩
  have big := mass_big.trans_le a.bottom
  obtain ⟨n,t⟩ := Ordinal.lt_iSup_iff.mp (max_lt big h)
  have le := add_le_add ((max_lt_iff.mp t).1.le) ((max_lt_iff.mp t).2.le)
  rw [← Ordinal.mul_two] at le
  have small : (2 : O) < omega0 ^ omega0 := by simpa using (natCast_lt_omega0 2).trans mass_big
  exact (le.trans_lt ((isNormal_mul_right (a.pos n)).strictMono small)).trans_le (a.growth (a.strict n))

abbrev original (Q : Declared.Order) : Set ℕ := Descent.inside OneY.PairPTO.ACA.standard Q.dom

/-- The marker is in the declared domain. Its externally measured rank is
still the one of the completed comparison. -/
theorem original_tail (h : ¬Repair o Q F) (b : R5KFairCompile.width Q m ≤ L) :
    ∃ i ∈ original Q, ∀ j, rank Q i ≤ rank Q j → ∃ ρ v, Flat Q j ρ ∧ Scene o ρ Q j L m v := by
  have a : Persistent o Q := not_not.mp (mt repair_iff.mpr h)
  obtain ⟨μ,t⟩ := R5KFairSpan.threshold a
  have le : peak μ ≤ Q.otp := le_of_not_gt (mt (original_iff t).mpr h)
  obtain ⟨i,r,l⟩ := R5KFairBoundary.original Q _ ((t.strict (fee L m+1)).trans_le le)
  refine ⟨i,r,fun j k => flat_scene b ?_⟩
  exact ((t.law _ Q j).mpr (l.trans k)).lower (by omega)

end R5KFairRepair
