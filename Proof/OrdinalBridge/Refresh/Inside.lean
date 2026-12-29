import OrdinalBridge.Refresh.LocalStatic
import TBMS.PTO.FairEmbed

/-! Local closure of the original weak-magma Fair order under static reflection.
The new model lies strictly inside the interval preceding the diagonal. -/
set_option autoImplicit false
namespace OrdinalBridge.LocalStatic
open OmegaY.PTO OneY.PairPTO Ordinal FairSeed
open TBMS.PTO.Interval (Piece)
open scoped Ordinal
noncomputable section
variable {X : Type} [LinearOrder X] [WellFoundedLT X] [Countable X]
  {α : Ordinal.{0}} {k : ℕ}
local notation "rk" => typein ((· < ·) : X → X → Prop)

/-- An infinite initial segment can be used as the set of static levels. -/
theorem levels {t : X} (ht : ω ≤ rk t) :
    ∃ (L : ℕ → ℕ → Prop) (_ : IsWellOrder ℕ L) (h : ℕ → X),
      (∀ ⦃i j⦄, L i j → h i < h j) ∧ (∀ i, h i < t) ∧ type L = rk t := by
  have lo := card_le_card ht
  rw [card_omega0,card_typein] at lo
  obtain ⟨e⟩ := Cardinal.eq.mp (Cardinal.mk_nat.trans (le_antisymm lo Cardinal.mk_le_aleph0))
  let L (i j : ℕ) := (e i).val < (e j).val
  let f : L ≃r Subrel ((· < ·) : X → X → Prop) (fun a => a < t) := ⟨e,Iff.rfl⟩
  letI := f.toRelEmbedding.isWellOrder
  exact ⟨L,inferInstance,fun i => (e i).val,fun _ _ l => l,fun i => (e i).property,
    (type_eq.mpr ⟨f⟩).trans (type_subrel _ _)⟩

def Inside (α β : Ordinal.{0}) :=
  ∃ (L : ℕ → ℕ → Prop) (_ : IsWellOrder ℕ L) (Y : Type) (_ : LinearOrder Y) (_ : WellFoundedLT Y),
    type L = α ∧ typeLT Y < β ∧ Nonempty (TBMS.PTO.Static L ((· < ·) : Y → Y → Prop))

theorem pair (P : Pair 1 ((· < ·) : X → X → Prop)) (a : ω ≤ α) (b : α < rk P.left) :
    Inside α (rk P.left) := by
  obtain ⟨t,ht⟩ := typein_surj _ (b.trans (typein_lt_type _ _))
  obtain ⟨L,w,h,s,g,u⟩ := levels (t:=t) (a.trans_eq ht.symm)
  obtain ⟨x,y,z,tx,xy,yz,zp,rel⟩ := TBMS.PTO.Interval.room P ((typein_lt_typein _).mp (ht.trans_lt b))
  refine ⟨L,w,Piece t y,inferInstance,inferInstance,u.trans ht,?_,⟨freeze P tx xy rel h s g⟩⟩
  let emb : ((· < ·) : Piece t y → Piece t y → Prop) ↪r
      Subrel ((· < ·) : X → X → Prop) (fun i => i < z) :=
    ⟨⟨fun v => ⟨v.val,v.property.2.trans_lt yz⟩,
      fun _ _ e => Subtype.ext (congrArg (fun w : {j : X // j < z} => w.val) e)⟩,Iff.rfl⟩
  exact (emb.ordinal_type_le.trans_eq (type_subrel _ _)).trans_lt ((typein_lt_typein _).mpr zp)

/-- Rebase a projected pair at the specified axis edge. -/
theorem axis_inside {W : Bands (k+1) 1 X} {x y : X} (c : W.R 0 (axis k x) x y)
    (a : ω ≤ α) (b : α < rk x) : Inside α (rk x) := by
  let P : Pair 1 ((· < ·) : X → X → Prop) :=
    { W.project with
      left := x
      right := y
      ordered := (W.valid c).2.2
      initial := by intro i l;rw [show i = 0 by omega];exact c }
  exact pair P a b

private theorem named (d : Fair.Naming (k+1) 0 X) (a : ω ≤ α) (b : α < rk (d.name.symm 2)) :
    Inside α (rk (d.name.symm 2)) := by
  let x := d.name.symm 2
  have e : mapKey d.name (axis k x) = axis k 2 := by
    funext i
    cases i using Fin.cases <;> simp [mapKey,axis,headKey,high,x]
  have c : d.witness.R 0 (axis k x) x d.witness.p := by
    refine ⟨1,?_⟩
    change (Fair.atTime (k+1) 0 1).Held 0 (mapKey d.name (axis k x))
      (d.name (d.name.symm 2)) (d.name (d.name.symm 0))
    rw [e,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact first_edge k 0
  exact axis_inside c a b

theorem two_inside (a : ω ≤ α) (b : α < two k) : Inside α (two k) := by
  let o := IsWellOrder.linearOrder (Fair.Lt (k+1) 0)
  let d : @Fair.Naming (k+1) 0 ℕ o := ⟨Equiv.refl _,fun _ _ => Iff.rfl⟩
  exact @named ℕ o ⟨Fair.wellFounded _ _⟩ inferInstance α k d a b

/-- Even the least static Fair order for any prescribed order of levels
strictly below name 2 can be placed strictly below that same name. -/
theorem two_closed (L : ℕ → ℕ → Prop) [IsWellOrder ℕ L] (b : type L < two k) :
    ∃ wo : IsWellOrder ℕ (TBMS.PTO.Fair.Lt L), @Ordinal.type _ _ wo < two k := by
  have a : ω ≤ type L := by
    have e := (Ordinal.card_type L).trans Cardinal.mk_nat
    simpa only [e,Cardinal.ord_aleph0] using (Cardinal.ord_card_le (type L))
  obtain ⟨M,w,Y,o,f,eq,l,⟨V⟩⟩ := two_inside a b
  obtain ⟨e⟩ := type_eq.mp eq.symm
  let W := TBMS.PTO.Static.restrict V e.toRelEmbedding
  letI := TBMS.PTO.Fair.ordered W
  obtain ⟨d⟩ := TBMS.PTO.Fair.embed W
  exact ⟨inferInstance,d.ordinal_type_le.trans_lt l⟩

#print axioms levels
#print axioms pair
#print axioms axis_inside
#print axioms two_inside
#print axioms two_closed
end
end OrdinalBridge.LocalStatic
