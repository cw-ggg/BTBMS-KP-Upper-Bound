import R5PosClosureGate
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 15000
noncomputable section
namespace R5Pos.Closure
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep Zeta
open scoped Ordinal
open Diag (ctrl)
open Fork (handle token)
open Vertical (image shift app col)
open Enum (Lift)
variable {x a b y h k : Expr} {c : Column} {m n v i j r q : ℕ} {w : GlobalWO} {θ α β : Ordinal.{0}}

theorem gate_fixed (w : GlobalWO) (z : BTBMS.Std) (e : enc z.val = gate n) : firstVal (rk w z) = rk w z := by
  letI := w
  choose s c using children z
  have t (m : ℕ) : enc (s m).val = stack n (m+1) := Option.some.inj ((c m).symm.trans (by rw [e,read_gate]))
  have lt (m : ℕ) : rk w (s m) < rk w z := by
    exact (Ordinal.typein_lt_typein BTBMS.Std.lt).mpr ((lt_iff _ _).mp (fs_lt (generated_of_std z.property)
      (by rw [e];simp [gate]) (c m)))
  have h : rk w z = ⨆ m, rk w (s m) := limit_eq w z e s c
  have pos := (lt 0).ne_bot
  apply le_antisymm _ first_strict.le_apply
  rw [firstVal,above pos,Ordinal.derivFamily_zero]
  apply family _ pos
  intro d hd
  have u : Order.succ d < rk w z := by
    apply lt_of_le_of_ne (Order.succ_le_iff.mpr hd)
    intro eq
    obtain ⟨x,ex,_⟩ := Vertical.predecessor w z eq.symm
    rw [e,gate,head] at ex
    cases (Expr.snoc.inj ex).2
  obtain ⟨x,ex⟩ := Ordinal.typein_surj BTBMS.Std.lt (u.trans (Ordinal.typein_lt_type _ _))
  rw [h,Ordinal.lt_iSup_iff] at u
  obtain ⟨m,f⟩ := u
  have p : Path (embed n (enc x.val)) (enc (s (m+1)).val) := by
    rw [t,push,←t]
    exact lift_path (generated_of_std (s m).property)
      (between w (s m) x ((Ordinal.typein_lt_typein BTBMS.Std.lt).mp (ex.trans_lt f))) n
  obtain ⟨y,v,b,r,l,_,ey,le⟩ := supply_under w x ex _ p
  have fix := Enum.local_fixed b r l (by decide) ey
  exact ⟨_,bot_le,le.trans (lt _).le,descend fix ((Ordinal.right_le_opow _ Ordinal.one_lt_omega0).trans le_add_self)⟩

theorem gate_cofinal (w : GlobalWO) (h : α < B w) :
    ∃ (n : ℕ) (z : BTBMS.Std), enc z.val = gate n ∧ α < rk w z ∧ rk w z < B w ∧ firstVal (rk w z) = rk w z := by
  letI := w
  obtain ⟨n,x,e,l,_,_⟩ := Fork.cofinal w h
  obtain ⟨y,g,t⟩ := (generated_iff _).mp (gate_std n)
  let z : BTBMS.Std := ⟨y,g⟩
  refine ⟨n,z,t,l.trans_le ?_,Ordinal.typein_lt_type _ _,gate_fixed w _ t⟩
  apply path_le;apply R4Prefix.columns (generated_of_std z.property)
  rw [show enc z.val = gate n from t,e]
  exact ⟨[_,_],rfl⟩

theorem first_next (w : GlobalWO) (h : α < B w) : Ordinal.nfp firstVal (Order.succ α) < B w := by
  obtain ⟨_,_,_,l,u,f⟩ := gate_cofinal w h
  exact (Ordinal.nfp_le_fp first_normal.monotone (Order.succ_le_iff.mpr l) f.le).trans_lt u

#print axioms first_normal
#print axioms gate_fixed
#print axioms gate_cofinal
#print axioms first_next
end R5Pos.Closure
