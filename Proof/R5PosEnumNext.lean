import R5PosEnumRead
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
noncomputable section
namespace R5Pos.Enum
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep Zeta
open scoped Ordinal
variable {F : Base}
variable {x a b y h : Expr} {c : Column} {n v i j k : ℕ} {w : GlobalWO} {θ : Ordinal.{0}}
open Fork (token)
open Diag (ctrl)
variable {z : BTBMS.Std}

theorem local_closed (ini : Lift F.fn w i b) (s : Solid b) (l : b.columns.length+1=slot j)
    (ij : i < j) (e : enc z.val = cap i j b) (lt : θ < rk w z) : F.diagonal θ < rk w z := by
  letI := w
  have h := successor_lt w e lt
  obtain ⟨a,ea⟩ := Ordinal.typein_surj BTBMS.Std.lt (h.trans (Ordinal.typein_lt_type _ _))
  obtain ⟨y,p,r⟩ := return_path w s l e a (ea.trans_lt h)
  rw [←F.zero] at ini
  have t := cover_all F w a ini s l ij y (u:=0) p (fun _ _ _ _ _ => bot_le)
  have k : θ < 0+ω^rk w a := (Order.lt_succ θ).trans_le ((ea.symm.trans_le
    (Ordinal.right_le_opow _ Ordinal.one_lt_omega0)).trans le_add_self)
  exact lt_of_le_of_lt (((F.regular θ).monotone bot_le).trans_eq
    (Ordinal.nfpFamily_fp (f:=F.lower (0+ω^rk w a)) (i:=⟨θ,k⟩) (F.regular _) _)) (t.trans_lt r)

theorem local_fixed (ini : Lift F.fn w i b) (s : Solid b) (l : b.columns.length+1=slot j)
    (ij : i < j) (e : enc z.val = cap i j b) : F.diagonal (rk w z) = rk w z := by
  obtain ⟨a,_,u,v⟩ := table w s l e
  apply le_antisymm _ F.strict.le_apply
  conv => lhs;rhs;rw [v]
  rw [F.continuous.map_iSup Ordinal.bddAbove_of_small]
  exact Ordinal.iSup_le fun m => (local_closed (F:=F) ini s l ij e (u m)).le

theorem return_cap (s : Solid b) (l : a.columns.length+1=slot j)
    (pre : (cap i j a).columns <+: b.columns) (g : Generated (mark (slot j) b)) :
    ∃ u k, b.columns <+: u.columns ∧ Solid u ∧ u.columns.length+1 = slot k ∧ j ≤ k ∧
      Path (cap i k u) (mark (slot j) b) := by
  obtain ⟨u,t,f,r,v⟩ := Limit.reach (i:=i) s l pre g
  have h := pre.length_le.trans t.length_le
  simp only [cap,ctrl,Expr.columns,List.length_append,List.length_singleton] at h
  let k := u.columns.length/2-1
  have len : u.columns.length+1=slot k := by unfold k;unfold slot at *;omega
  refine ⟨u,k,t,f,len,by unfold slot at *;omega,?_⟩
  rw [len] at v
  simp [head,token,single,raiseColumn,raise,bump,show 1 < slot j by unfold slot;omega,
    show slot j+(slot k-slot j)=slot k by omega,show slot j+1+(slot k-slot j)=slot k+1 by omega] at v
  exact v

theorem promote (ini : Lift F.fn w i b) (s : Solid b) (l : b.columns.length+1=slot j)
    (ij : i < j) : Lift F.next.fn w j (cap i j b) := by
  apply lift_of_marker F.next.normal (next:=Ordinal.nfp F.diagonal)
    (Ordinal.nfp_monotone F.continuous.monotone) (Ordinal.deriv_succ _)
  · intro z e
    change Ordinal.deriv F.diagonal 0 ≤ _
    rw [Ordinal.deriv_zero_right]
    exact Ordinal.nfp_le_fp F.continuous.monotone bot_le (local_fixed (F:=F) ini s l ij e).le
  intro u z pre p e
  have g := generated_of_std z.property
  rw [e] at g
  obtain ⟨a,k,h,t,r,jk,v⟩ := return_cap p l pre g
  obtain ⟨x,gx,ex⟩ := (generated_iff _).mp (generated g v)
  let y : BTBMS.Std := ⟨x,gx⟩
  have ey : enc y.val = cap i k a := ex
  have hb : b.columns <+: a.columns := (((List.prefix_append ..).trans (List.prefix_append ..)).trans pre).trans h
  have fp := local_fixed (F:=F) (extend ini hb) t r (ij.trans_le jk) ey
  have lo : rk w u < rk w y := by
    apply strict_prefix
    · rw [ey];exact h.trans ((List.prefix_append ..).trans (List.prefix_append ..))
    rw [ey];intro eq
    have q := congrArg (fun b : Expr => b.columns.length) eq
    simp only [cap,ctrl,Expr.columns,List.length_append,List.length_singleton] at q
    have := h.length_le;omega
  exact (Ordinal.nfp_le_fp F.continuous.monotone (Order.succ_le_iff.mpr lo) fp.le).trans
    (path_le w y z (by rw [ey,e];exact v))

#print axioms local_fixed
#print axioms promote
end R5Pos.Enum
