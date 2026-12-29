import R5KFullRoutePlay
import R5KFairBoundaryCut

/-! A proof may skip a finite set of rows, at arbitrary positions.
The control still uses the original comparison code and original graph. -/
set_option autoImplicit false
noncomputable section
namespace R5KFullRoute
open Ordinal OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin GapStudy.Separation
open OneY.PairPTO.ACA
open scoped Classical
variable {Q P : Declared.Order} {n : ℕ}

abbrev provable (Q : Declared.Order) := Bare.proves Schema.KNamed Q
abbrev inside (Q : Declared.Order) := Descent.inside standard Q.dom
abbrev rank (Q : Declared.Order) := @typein _ (Prior Q) Q.wo

def Erase (Q : Declared.Order) (n : ℕ) := ∃ P : Declared.Order, provable P ∧
  P.rel = Q.rel ∧ (∀ x, inside P x → inside Q x) ∧ Handles P ∧
  ∃ S : Finset (Row Q), S.card ≤ n ∧ ∀ x : Row Q, x ∉ S → inside P x.val

private theorem finite_tail {a b : Ordinal.{0}} (h : a < b) (n : ℕ) : a + n < b + n := by
  induction n with
  | zero => simpa
  | succ n ih => rw [Nat.cast_succ,← add_assoc,← add_assoc]; exact Order.succ_lt_succ ih

theorem remove (same : P.rel = Q.rel) (S : Finset (Row Q))
    (take : ∀ x : Row Q, x ∉ S → inside P x.val) : Q.otp ≤ P.otp + S.card := by
  letI := P.wo
  letI := Q.wo
  have trans {x y z} (l : Prior Q x y) (k : Prior Q y z) : Prior Q x z :=
    (typein_lt_typein _).mp (((typein_lt_typein _).mpr l).trans ((typein_lt_typein _).mpr k))
  let before (x : Row Q) := S.filter (fun y => Prior Q y x)
  let test (x : Row Q) (h : x ∉ S) := rank P ⟨x.val,take x h⟩
  have rec_bound (x : Row Q) (α : Ordinal.{0})
      (small : ∀ y, Prior Q y x → ∀ h : y ∉ S, test y h < α) :
      rank Q x ≤ α + (before x).card := by
    induction x using Q.wo.wf.induction generalizing α with
    | h x ih =>
      by_contra! bad
      obtain ⟨y,e⟩ := typein_surj (Prior Q) (bad.trans (typein_lt_type _ _))
      have l : Prior Q y x := (typein_lt_typein _).mp (e.trans_lt bad)
      have sub : before y ⊆ before x := by
        intro z m
        obtain ⟨a,b⟩ := Finset.mem_filter.mp m
        exact Finset.mem_filter.mpr ⟨a,trans b l⟩
      apply e.not_lt
      by_cases t : y ∈ S
      · have k : (before y).card < (before x).card := Finset.card_lt_card
          ((Finset.ssubset_iff_of_subset sub).mpr ⟨y,Finset.mem_filter.mpr ⟨t,l⟩,
            fun m => (typein_lt_typein (Prior Q)).mpr (Finset.mem_filter.mp m).2 |>.false⟩)
        exact (ih y l α (fun z u => small z (trans u l))).trans_lt
          (add_lt_add_right (Nat.cast_lt.mpr k) _)
      have v : ∀ z, Prior Q z y → ∀ h : z ∉ S, test z h < test y t := by
        intro z u h
        apply (typein_lt_typein (Prior P)).mpr
        change standard P.rel z.val y.val
        rw [same]; exact u
      exact ((ih y l _ v).trans_lt (finite_tail (small y l t) _)).trans_le
        (add_le_add_right (Nat.cast_le.mpr (Finset.card_le_card sub)) _)
  by_contra! bad
  obtain ⟨x,e⟩ := typein_surj (Prior Q) bad
  have u : before x ⊆ S := Finset.filter_subset _ _
  apply e.not_lt
  by_cases t : x ∈ S
  · have k : (before x).card < S.card := Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset u).mpr ⟨x,t,fun m =>
        (typein_lt_typein (Prior Q)).mpr (Finset.mem_filter.mp m).2 |>.false⟩)
    exact (rec_bound x P.otp (fun _ _ _ => typein_lt_type _ _)).trans_lt
      (add_lt_add_right (Nat.cast_lt.mpr k) _)
  have v : ∀ z, Prior Q z x → ∀ h : z ∉ S, test z h < test x t := by
    intro z l h
    apply (typein_lt_typein (Prior P)).mpr
    change standard P.rel z.val x.val
    rw [same]; exact l
  exact ((rec_bound x _ v).trans_lt (finite_tail (typein_lt_type _ _) _)).trans_le
    (add_le_add_right (Nat.cast_le.mpr (Finset.card_le_card u)) _)

theorem Erase.bound (o : OrderD) (d : Erase Q n) : Q.otp ≤ mass o + n := by
  obtain ⟨P,_,same,_,c,S,k,t⟩ := d
  exact (remove same S t).trans (add_le_add ((exact o).mp c) (Nat.cast_le.mpr k))

/-- The missing rows in the converse can all lie at the very end. -/
theorem erased (o : OrderD) (p : provable Q) (l : Q.otp ≤ mass o + n) : Erase Q n := by
  letI := Q.wo
  by_cases s : Q.otp ≤ mass o
  · exact ⟨Q,p,rfl,fun _ => id,(exact o).mpr s,∅,by simp,fun x _ => x.property⟩
  obtain ⟨x,e⟩ := typein_surj (Prior Q) (not_le.mp s)
  obtain ⟨P,h,r,k,w⟩ := R5KFairBoundary.cut p x
  refine ⟨P,r,h,fun i a => ((w i).mp a).1,(exact o).mpr (k.trans e).le,?_⟩
  let S := {y : Row Q | mass o ≤ rank Q y}
  let g (y : Row Q) := rank Q y - mass o
  have maps : Set.MapsTo g S ↑((Finset.range n).image (fun a : ℕ => (a : Ordinal.{0}))) := by
    intro y a
    have lt : g y < n := by
      apply (isNormal_add_right (mass o)).strictMono.lt_iff_lt.mp
      change mass o + (rank Q y - mass o) < _
      rw [Ordinal.add_sub_cancel_of_le a]
      exact (typein_lt_type _ _).trans_le l
    obtain ⟨i,v⟩ := lt_omega0.mp (lt.trans (natCast_lt_omega0 n))
    exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (Nat.cast_lt.mp (v ▸ lt)),v.symm⟩
  have inj : Set.InjOn g S := by
    intro a u b v eq
    exact (typein_inj (Prior Q)).mp ((Ordinal.add_sub_cancel_of_le u).symm.trans
      ((congrArg (fun t => mass o + t) eq).trans (Ordinal.add_sub_cancel_of_le v)))
  have fin := Set.Finite.of_injOn maps inj (Finset.finite_toSet _)
  refine ⟨fin.toFinset,?_,?_⟩
  · rw [← fin.coe_toFinset] at maps inj
    exact (Finset.card_le_card_of_injOn _ maps inj).trans
      (Finset.card_image_le.trans (Finset.card_range n).le)
  intro y a
  have b : rank Q y < mass o := not_le.mp fun t => a ((Set.Finite.mem_toFinset fin).mpr t)
  exact (w _).mpr ⟨y.property,(typein_lt_typein (Prior Q)).mp (b.trans_eq e.symm)⟩

theorem erase_iff (o : OrderD) (p : provable Q) : Erase Q n ↔ Q.otp ≤ mass o + n :=
  ⟨Erase.bound o,erased o p⟩

theorem finite_iff (o : OrderD) (p : provable Q) :
    (∃ n, Erase Q n) ↔ Q.otp < mass o + omega0 := by
  rw [Ordinal.lt_add_iff omega0_pos.ne']
  constructor
  · rintro ⟨n,h⟩; exact ⟨_,natCast_lt_omega0 n,h.bound o⟩
  rintro ⟨b,l,h⟩
  obtain ⟨n,rfl⟩ := lt_omega0.mp l
  exact ⟨n,erased o p h⟩

#print axioms remove
#print axioms erase_iff
#print axioms finite_iff
end R5KFullRoute
