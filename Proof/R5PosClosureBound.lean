import R5PosClosureSeed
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

theorem cofinal (w : GlobalWO) (h : θ < B w) (p : α < B w) :
    ∃ z : BTBMS.Std, α < rk w z ∧ rk w z < B w ∧ ∀ i ≤ θ, diag i (rk w z) = rk w z := by
  letI := w
  obtain ⟨n,u⟩ := large w (max_lt (Vertical.add_one w h) p)
  have l : rk w (point (n+1)) < rk w (point (n+2)) :=
    (Ordinal.typein_lt_typein BTBMS.Std.lt).mpr (seed_strict (by omega : n+2<n+3))
  obtain ⟨q,r⟩ := max_lt_iff.mp (u.trans l)
  obtain ⟨x,e⟩ := Ordinal.typein_surj BTBMS.Std.lt (Vertical.add_one w h)
  obtain ⟨z,v,t,s,f,b,y⟩ := supply_first w x e (e.trans_lt q)
  have k := Enum.local_fixed t s f (by decide) y
  refine ⟨z,r.trans (Order.succ_le_iff.mp (price w _ _ b y)),Ordinal.typein_lt_type _ _,fun i d => ?_⟩
  exact descend k (d.trans ((Ordinal.right_le_opow _ Ordinal.one_lt_omega0).trans le_add_self))

theorem strict (w : GlobalWO) (h : θ < B w) (p : α < B w) :
    Ordinal.nfpFamily (lower θ) (Order.succ α) < B w := by
  obtain ⟨_,l,u,f⟩ := cofinal w h p
  exact (Ordinal.nfpFamily_le_fp (f:=lower θ) (fun i => (H i.val).continuous.monotone)
    (Order.succ_le_iff.mpr l) (fun i => (f _ i.property.le).le)).trans_lt u

theorem closed (w : GlobalWO) (h : θ < B w) (p : α < B w) (q : β < B w) :
    (H θ).level α β < B w := by
  obtain ⟨_,l,u,f⟩ := cofinal w h (max_lt p q)
  obtain ⟨r,t⟩ := max_lt_iff.mp l
  have e := f θ le_rfl
  exact (((H θ).regular α).strictMono t).trans_eq
    ((congrArg ((H θ).level α) e.symm).trans (((H θ).fp r).trans e)) |>.trans u

theorem fn_closed (w : GlobalWO) (h : θ < B w) (p : α < B w) : (H θ).fn α < B w := by
  rw [←(H θ).zero];exact closed w h (Vertical.pos w) p

theorem diag_closed (w : GlobalWO) (h : θ < B w) (p : α < B w) : diag θ α < B w :=
  closed w h p (Vertical.pos w)

theorem fixed (w : GlobalWO) (h : θ < B w) : diag θ (B w) = B w := by
  letI := w
  have e : B w = ⨆ n : ℕ, rk w (point (n+1)) := by
    apply le_antisymm
    · apply le_of_forall_lt
      intro a ha
      obtain ⟨n,t⟩ := large w ha
      exact t.trans_le (Ordinal.le_iSup _ n)
    exact Ordinal.iSup_le (fun _ => (Ordinal.typein_lt_type _ _).le)
  apply le_antisymm _ (H θ).strict.le_apply
  conv => lhs;rhs;rw [e]
  rw [(H θ).continuous.map_iSup Ordinal.bddAbove_of_small]
  exact Ordinal.iSup_le fun _ => (diag_closed w h (Ordinal.typein_lt_type _ _)).le

theorem endpoint (w : GlobalWO) : (H (B w)).fn 0 = B w := by
  rw [above (Vertical.pos w).ne',Ordinal.derivFamily_zero]
  refine le_antisymm (Ordinal.nfpFamily_le_fp (f:=lower (B w)) (fun i => (H i.val).continuous.monotone)
    bot_le (fun i => (fixed w i.property).le)) ?_
  rw [←Ordinal.derivFamily_zero,←above (Vertical.pos w).ne']
  exact first_strict.le_apply

#print axioms cofinal
#print axioms closed
#print axioms strict
#print axioms endpoint
end R5Pos.Closure
