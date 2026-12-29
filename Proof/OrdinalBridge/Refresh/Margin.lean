import OrdinalBridge.Refresh.NewPoint
import OrdinalBridge.Refresh.Specific

/-! Further room inside the first return. Even a fully finite
diagonal carries all smaller infinite static level orders. -/
set_option autoImplicit false
namespace OrdinalBridge.LocalStatic
open OmegaY.PTO OmegaY.Keys Ordinal FairSeed
open TBMS.PTO.Interval (Piece)
open scoped Ordinal
noncomputable section
variable {X : Type} [LinearOrder X] {k : ℕ} {W : Bands (k+1) 1 X} {x y t : X} {q : Key (k+1) X}
  {α : Ordinal.{0}}
local notation "rk" => typein ((· < ·) : X → X → Prop)

/-- A first-coordinate diagonal suffices to project any smaller fixed root.
The first copy ends at x. A second reflection moves that endpoint below x. -/
theorem room (e : W.R 0 q x y) (h : q 0 = ↑x) (l : t < x) :
    ∃ a b, t < a ∧ a < b ∧ b < x ∧ W.R 0 (axis k t) a b := by
  let f : Fin 2 → X := ![t,x]
  have s : StrictMono f := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i;fin_cases i;exact l
  have u : axis k t < q := by
    refine ⟨0,fun i hi => (Fin.not_lt_zero i hi).elim,?_⟩
    simpa [axis,headKey,h] using l
  have b (i) : f i < y := (s.monotone (Fin.le_last i)).trans_lt (W.valid e).2.2
  obtain ⟨g,m,d,fix,_,ends⟩ := W.reflect f 1 s b e
  have g0 : g 0 = t := fix _ (by decide : (0 : Fin 2) < 1)
  have a := ends 0 (axisTerm k 0) 1
  rw [axis_eq,axis_eq,g0] at a
  have w : W.R 0 (axis k t) (g 1) x := a (.inr ⟨rfl,u⟩)
    (W.weaken e ((axis_fits ..).mpr l.le) u.le)
  have tg := g0.symm.trans_lt (m (by decide : (0 : Fin 2) < 1))
  let f' : Fin 3 → X := ![t,g 1,x]
  have s' : StrictMono f' := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i;fin_cases i
    · exact tg
    exact d 1
  have b' (i) : f' i < y := (s'.monotone (Fin.le_last i)).trans_lt (W.valid e).2.2
  obtain ⟨r,z,c,fixed,keep,_⟩ := W.reflect f' 2 s' b' e
  have v := keep 0 (axisTerm k 0) 1 2
  rw [axis_eq,axis_eq,fixed 0 (by decide)] at v
  exact ⟨_,_,(show r 0 = t from fixed 0 (by decide)).symm.trans_lt
    (z (by decide : (0 : Fin 3) < 1)),z (by decide : (1 : Fin 3) < 2),c 2,v w⟩

def Closed (β : Ordinal.{0}) := ω ^ β = β ∧ ∀ a, ω ≤ a → a < β → Inside a β

variable [WellFoundedLT X] [Countable X]

theorem diagonal (e : W.R 0 q x y) (h : q 0 = ↑x) : Closed (rk x) := by
  refine ⟨diagonal_fixed e h,?_⟩
  intro a l u
  obtain ⟨t,ht⟩ := typein_surj _ (u.trans (typein_lt_type _ _))
  obtain ⟨L,w,r,s,g,p⟩ := levels (t:=t) (l.trans_eq ht.symm)
  obtain ⟨i,j,ti,ij,jx,c⟩ := room e h ((typein_lt_typein _).mp (ht.trans_lt u))
  obtain ⟨z,_,jz,zw,wx,_⟩ := room e h jx
  refine ⟨L,w,Piece t j,inferInstance,inferInstance,p.trans ht,?_,⟨freeze W.project ti ij c r s g⟩⟩
  let emb : ((· < ·) : Piece t j → Piece t j → Prop) ↪r
      Subrel ((· < ·) : X → X → Prop) (fun i => i < z) :=
    ⟨⟨fun v => ⟨v.val,v.property.2.trans_lt jz⟩,
      fun _ _ h => Subtype.ext (congrArg (fun w : {j : X // j < z} => w.val) h)⟩,Iff.rfl⟩
  exact (emb.ordinal_type_le.trans_eq (type_subrel _ _)).trans_lt ((typein_lt_typein _).mpr (zw.trans wx))

omit [WellFoundedLT X] [Countable X] in
theorem full_return (c : W.R 0 q x y) (u : diag k (k+1) x < q) (l : t < x) :
    ∃ z, t < z ∧ z < x ∧ W.R 0 (diag k (k+1) z) z x := by
  let f : Fin 2 → X := ![t,x]
  have s : StrictMono f := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i;fin_cases i;exact l
  have b (i) : f i < y := (s.monotone (Fin.le_last i)).trans_lt (W.valid c).2.2
  obtain ⟨g,m,d,fix,_,ends⟩ := W.reflect f 1 s b c
  have g0 : g 0 = t := fix _ (by decide : (0 : Fin 2) < 1)
  have v : Fits (diag k (k+1) x) x := by
    have a : ∀ i, diag k (k+1) x i = ↑x := by intro i;exact if_pos i.isLt
    exact ⟨fun i j _ => ((a i).trans (a j).symm).le,fun i z h => (WithTop.coe_eq_coe.mp ((a i).symm.trans h)).ge⟩
  have read (p : Fin 2 → X) : eval (fun _ : Fin (k+1) => some 1) p = diag k (k+1) (p 1) := by
    funext i;exact (if_pos i.isLt).symm
  have r := ends 0 (fun _ => some 1) 1
  rw [read,read] at r
  exact ⟨_,g0.symm.trans_lt (m (by decide : (0 : Fin 2) < 1)),d 1,r (.inr ⟨rfl,u⟩) (W.weaken c v u.le)⟩

def Many (δ : Ordinal.{0}) := ∀ a, a < δ → ∃ β, a < β ∧ β < δ ∧ Closed β

theorem many (c : W.R 0 q x y) (u : diag k (k+1) x < q) : Many (rk x) := by
  intro a h
  obtain ⟨t,ht⟩ := typein_surj _ (h.trans (typein_lt_type _ _))
  obtain ⟨z,l,r,e⟩ := full_return c u ((typein_lt_typein _).mp (ht.trans_lt h))
  exact ⟨_,ht.symm.trans_lt ((typein_lt_typein _).mpr l),(typein_lt_typein _).mpr r,
    diagonal e (by simp [diag])⟩

omit [WellFoundedLT X] [Countable X] in
theorem earlier {j : ℕ} (h : j ≤ k) (x : X) : diag k (k+1) x < diag k j x := by
  refine ⟨⟨j,Nat.lt_succ_of_le h⟩,?_,?_⟩
  · intro i l
    change i.val < j at l
    simp only [diag,Pi.toLex_apply,if_pos l,if_pos i.isLt]
  simp [diag,h]

private theorem cofinal_aux (d : Fair.Naming (k+2) 0 X) (h : α < rk (d.name.symm 2)) :
    ∃ β, α < β ∧ β < rk (d.name.symm 2) ∧ Closed β := by
  have u : (Fair.atTime (k+2) 0 1).Held 0 (diag (k+1) 1 2) 2 0 := by
    have a : diag (k+1) 1 2 = axis (k+1) 2 := by
      funext i;cases i using Fin.cases <;> simp [diag,axis,headKey,high]
    rw [a];exact first_edge (k+1) 0
  have e := Deeper.edge d u
  exact many e (earlier (by omega) _) _ h

private theorem inner_aux (d : Fair.Naming (k+3) 0 X) : Many (rk (d.name.symm 6557)) := by
  have e := Deeper.edge d (Deeper.born (by omega : 1 ≤ k+2))
  exact many e (earlier (by omega) _)

theorem inner_many (k : ℕ) : Many (Deeper.inner (k+2)) := by
  let o := IsWellOrder.linearOrder (Fair.Lt (k+3) 0)
  let d : @Fair.Naming (k+3) 0 ℕ o := ⟨Equiv.refl _,fun _ _ => Iff.rfl⟩
  exact @inner_aux ℕ o k ⟨Fair.wellFounded _ _⟩ inferInstance d

theorem cofinal (h : α < two (k+1)) : ∃ β, α < β ∧ β < two (k+1) ∧ Closed β := by
  let o := IsWellOrder.linearOrder (Fair.Lt (k+2) 0)
  let d : @Fair.Naming (k+2) 0 ℕ o := ⟨Equiv.refl _,fun _ _ => Iff.rfl⟩
  exact @cofinal_aux ℕ o k α ⟨Fair.wellFounded _ _⟩ inferInstance d h

#print axioms room
#print axioms diagonal
#print axioms full_return
#print axioms many
#print axioms earlier
#print axioms inner_many
#print axioms cofinal
end
end OrdinalBridge.LocalStatic
