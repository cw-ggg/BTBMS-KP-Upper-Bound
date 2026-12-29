import R4TbmsBoard

/-! Split the levels into three consecutive sequences for a slab followed by local packets. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.R4Tbms
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested
open scoped Ordinal
noncomputable section
open More (Setup RoomAt Bands Entry ValidTail Trail)
variable {δ : Bands}
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z v : X} {I J S T : Finset X}
  {k q j t u a b h : ℕ} {C : Env X} {V B Y A : Diagram} {ρ : ℕ → ℕ}
variable {m P o F : Key} {d c i : ℕ}
variable {β : Ordinal.{0}}

theorem levels [IsWellOrder ℕ L] (W : Static L ((· < ·) : X → X → Prop))
    (ha : ω+β+ω+ω+(R four+1)+1 < type L) :
    ∃ k q ρ δ j n, Setup W k q ρ δ j n ∧ Next.Fund Further.root W k q ∧ β ≤ typein L q := by
  obtain ⟨n,hn⟩ := typein_surj L ha
  have hi : ω+β+ω+ω+(R four+1) < typein L n := (Order.lt_succ _).trans_eq hn.symm
  obtain ⟨j,hj⟩ := typein_surj L (hi.trans (typein_lt_type _ _))
  have jn := (typein_lt_typein L).mp (hj.trans_lt hi)
  have second (a : ℕ) : ω+β+ω+(a : Ordinal.{0}) < typein L j :=
    (add_lt_add_right (natCast_lt_omega0 a) (ω+β+ω)).trans_le (le_self_add.trans_eq hj.symm)
  choose r hr using fun a => typein_surj L ((second a).trans (typein_lt_type _ _))
  have up {a b : ℕ} (l : a < b) : L (r a) (r b) := by
    apply (typein_lt_typein L).mp
    rw [hr,hr];exact add_lt_add_right (Nat.cast_lt.mpr l) _
  have small' (a : ℕ) : ω+β+(a : Ordinal.{0}) < typein L (r 0) := by
    rw [hr,Nat.cast_zero,add_zero];exact add_lt_add_right (natCast_lt_omega0 a) _
  choose σ hs using fun a => typein_surj L ((small' a).trans (typein_lt_type _ _))
  have upσ {a b : ℕ} (l : a < b) : L (σ a) (σ b) := by
    apply (typein_lt_typein L).mp
    rw [hs,hs];exact add_lt_add_right (Nat.cast_lt.mpr l) _
  have small (n : ℕ) : (n : Ordinal.{0}) < typein L (σ 0) :=
    by rw [hs,Nat.cast_zero,add_zero];exact (natCast_lt_omega0 n).trans_le le_self_add
  choose i eq using fun n => typein_surj L ((small n).trans (typein_lt_type _ _))
  let I : Beyond.Levels L := ⟨i,fun n => (typein_lt_typein L).mp (by rw [eq,eq];simp)⟩
  let ρ (N : ℕ) := i (3+N)
  have scale : Scale L (i 3) ρ := by
    refine ⟨rfl,?_⟩
    intro a b ab
    apply (typein_lt_typein L).mp
    unfold ρ
    rw [eq,eq];exact Nat.cast_lt.mpr (by omega)
  have below (N : ℕ) : L (ρ N) (σ 0) := (typein_lt_typein L).mp ((eq _).trans_lt (small _))
  have p : Pays W (i 2) epsilon := pay_fn I 0
  have mid (a b : ℕ) : L (ρ a) (σ b) := by
    cases b with
    | zero => exact below a
    | succ b => exact _root_.trans (below a) (upσ (Nat.zero_lt_succ _))
  have inner : Further.Inner W (i 2) (i 3) ρ ⟨σ 0,σ 1⟩ (σ 2) (σ 3) :=
    ⟨p,I.lt 2,⟨scale,below,upσ (by decide),mid 0 1⟩,upσ (by decide),upσ (by decide)⟩
  let τ (a : ℕ) := σ (3+a)
  have outer : Scale L (σ 3) τ := ⟨rfl,fun h => upσ (by omega)⟩
  have ub (a : ℕ) : L (τ a) (r 0) := (typein_lt_typein L).mp ((hs _).trans_lt (small' _))
  have pay : Pays W (σ 2) epsilon := by
    intro x S a s e
    exact p s (fun _ ht => W.weaken (e _ ht) (_root_.trans (I.lt 2) (mid 0 2)))
  exact ⟨σ 2,σ 3,τ,⟨r 0,r 1⟩,j,n,⟨pay,inner.step,⟨outer,ub,up (by decide),
    _root_.trans (ub 0) (up (by decide))⟩,(typein_lt_typein L).mp ((hr _).trans_lt (second _)),jn,
    (Order.lt_succ _).le.trans (le_add_self.trans_eq hj.symm)⟩,Further.slab_fund inner,by rw [hs];exact le_add_self.trans le_self_add⟩

#print axioms levels
end
end OrdinalBridge.TbmsLower.Higher.Multi.R4Tbms
