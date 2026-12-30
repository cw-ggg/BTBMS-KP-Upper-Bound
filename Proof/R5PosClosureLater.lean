import R5PosClosureTop
set_option autoImplicit false
noncomputable section
namespace R5Pos.Closure
open Ordinal Enum R5AdmissibleDomain
open scoped Ordinal
variable {θ α β : Ordinal.{0}}

theorem finite (n : ℕ) : H n = stage n := by
  induction n using Nat.rec with
  | zero => rw [Nat.cast_zero,zero];rfl
  | succ n ih => rw [Nat.cast_succ,succ,ih];rfl

theorem limit_fn (θ : Ordinal.{0}) (f : ℕ → Base) (e : ∀ n : ℕ, H (θ+n) = f n) :
    (H (θ+ω)).fn = derivFamily (fun i => (f i).diagonal) := by
  have p : θ+ω ≠ 0 := (omega0_pos.trans_le le_add_self).ne'
  rw [above p]
  have eq : Set.range (derivFamily (lower (θ+ω))) = Set.range (derivFamily (fun i => (f i).diagonal)) := by
    apply Set.ext
    intro x
    rw [mem_range_derivFamily (f:=lower _) (fun i => (H i.val).continuous),
      mem_range_derivFamily (f:=fun i => (f i).diagonal) (fun i => (f i).continuous)]
    constructor
    · intro l i
      rw [←e]
      exact l ⟨θ+i,add_lt_add_right (natCast_lt_omega0 i) θ⟩
    intro l i
    have t : i.val < θ+ω := i.property
    conv at t => rhs;rw [←Ordinal.iSup_natCast,Ordinal.add_iSup]
    rw [Ordinal.lt_iSup_iff] at t
    obtain ⟨n,h⟩ := t
    have r := l n
    rw [←e] at r
    exact descend r h.le
  exact (enumOrd_range (isNormal_derivFamily _).strictMono).symm.trans
    ((congrArg enumOrd eq).trans (enumOrd_range (isNormal_derivFamily _).strictMono))

theorem omega : H ω = omegaBase := by
  have h := limit_fn 0 stage (by intro n;rw [zero_add,finite])
  rw [zero_add] at h
  exact ext (congrArg Set.range h)

theorem later_eq (n : ℕ) : H (ω+n) = later n := by
  induction n using Nat.rec with
  | zero => rw [Nat.cast_zero,add_zero,omega];rfl
  | succ n ih => rw [Nat.cast_succ,←add_assoc,succ,ih];rfl

theorem later_fn : (H (ω+ω)).fn = derivFamily laterD := limit_fn ω later later_eq

theorem omega_lt (w : GlobalWO) : ω < B w := by
  have o : 1 < B w := by simpa using Vertical.add_one w (Vertical.pos w)
  simpa using Deep.omega_power w o

theorem later_bound (w : GlobalWO) : ω + ω < B w := by
  have t := isPrincipal_add_omega0_opow (B w)
  rw [Deep.epsilon w] at t
  exact t (omega_lt w) (omega_lt w)

theorem later_closed (w : GlobalWO) (h : α < B w) : derivFamily laterD α < B w := by
  rw [←later_fn];exact fn_closed w (later_bound w) h

theorem later_next (w : GlobalWO) (h : α < B w) : nfp (derivFamily laterD) (Order.succ α) < B w := by
  obtain ⟨_,l,u,f⟩ := cofinal w (later_bound w) h
  rw [←later_fn]
  exact (nfp_le_fp (H _).normal.monotone (Order.succ_le_iff.mpr l) (Enum.down (f _ le_rfl)).le).trans_lt u

theorem later_fixed (w : GlobalWO) : derivFamily laterD (B w) = B w := by
  rw [←later_fn];exact Enum.down (fixed w (later_bound w))

#print axioms later_fn
#print axioms later_closed
#print axioms later_next
#print axioms later_fixed
end R5Pos.Closure
