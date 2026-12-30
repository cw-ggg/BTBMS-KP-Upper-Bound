import R5PosUniformCopy
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 18000
noncomputable section
namespace R5Pos.Uniform
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R5AdmissibleDomain Deep Zeta
open R4Validity hiding frame
open scoped Ordinal
open Diag (ctrl)
open Fork (handle token)
open Vertical (image shift app col)
open Enum (Lift Base)
open Closure (pack pad frame bunch frame_solid snoc_solid start child advance_path pad_solid pad_len pad_ext first reach price)
variable {x a b y h k : Expr} {c : Column} {m n v i j r q : ℕ} {w : GlobalWO} {θ α β : Ordinal.{0}}
open Enum (cell)
variable {z : BTBMS.Std}

theorem cap_prefix (q j : ℕ) (b : Expr) : b.columns <+: (cap q j b).columns :=
  (((List.prefix_append ..).trans (List.prefix_append ..)).trans (List.prefix_append ..)).trans (List.prefix_append ..)

theorem cap_solid (q j : ℕ) (s : Solid b) : Solid (cap q j b) :=
  snoc_solid (frame_solid _ (snoc_solid s (by simp [head]))) (by simp [head])

theorem Root.pos (hq : Root q j) : 1 ≤ q := by
  rcases hq with rfl|⟨i,rfl,_⟩
  · exact le_rfl
  unfold slot;omega

namespace Scale
variable (S : Scale)

theorem local_fixed (hq : Root q j) (s : Solid b) (l : b.columns.length+1=slot j)
    (ini : Lift (S.H 0).fn w j (cell q j b)) (e : enc z.val = cap q j b) : S.firstVal (rk w z) = rk w z := by
  letI := w
  obtain ⟨_,_,lt,_⟩ := table w hq.pos s l e
  have pos := (lt 0).ne_bot
  apply le_antisymm _ S.first_strict.le_apply
  rw [firstVal,S.above pos,Ordinal.derivFamily_zero]
  apply S.family _ pos
  intro d hd
  have u := successor_lt w e (successor_lt w e hd)
  obtain ⟨x,ex⟩ := Ordinal.typein_surj BTBMS.Std.lt (u.trans (Ordinal.typein_lt_type _ _))
  obtain ⟨y,p,r⟩ := return_path w hq.pos s l e x (ex.trans_lt u)
  obtain ⟨a,ea,ra⟩ := Vertical.predecessor w x ex
  rw [ea] at p
  have t : Path (pack q (slot j) (enc a.val) 3 b) (enc y.val) :=
    (Relation.ReflTransGen.single (show Raw.Step _ (wrap q j b ((enc a.val).snoc .nil)) from
      ⟨by simp [wrap,pack],2,Closure.start (b:=frame (slot j) (ctrl q b)) (by simp [frame,ctrl,Expr.columns,l]) 2 _⟩)).trans p
  have adv := advance_path l (by unfold slot;omega) (generated_of_std a.property) (by decide)
    (generated (generated_of_std y.property) t)
  rw [show slot j+6=slot (j+3) by unfold slot;omega] at adv
  let v := pad q (slot j) (enc a.val) 2 b
  have ev : Lift (S.H 0).fn w j v := fun h => ini ((show (cell q j b).columns <+: v.columns from
    (((List.prefix_append ..).trans (List.prefix_append ..)).trans (List.prefix_append ..)).trans (List.prefix_append ..)).trans h)
  have g := generated_of_std y.property
  have bound := S.cover_all w a ev (pad_solid s _ _ _ _) (pad_len _ _ _ l) (by omega) y
    ((first (generated g (adv.trans t))).trans (adv.trans t)) (u:=0) (fun _ _ _ _ _ _ => bot_le)
  have h : d < 0+ω^rk w a := (Order.lt_succ d).trans_le ((ra.symm.trans_le
    (Ordinal.right_le_opow _ Ordinal.one_lt_omega0)).trans le_add_self)
  exact ⟨_,bot_le,bound.trans r.le,Ordinal.nfpFamily_fp (f:=S.lower (0+ω^rk w a)) (i:=⟨d,h⟩) (S.H d).continuous _⟩

theorem promote_of (hq : Root q j) (initial : ∀ z : BTBMS.Std, enc z.val = cap q j b → S.firstVal (rk w z) = rk w z)
    (f : ∀ {u : Expr} {k : ℕ} {z : BTBMS.Std}, (cap q j b).columns <+: u.columns →
    Solid u → u.columns.length+1 = slot k → j ≤ k → enc z.val = cap q k u → S.firstVal (rk w z) = rk w z)
    (l : b.columns.length+1=slot j) : Lift S.derivative.fn w j (cap q j b) := by
  apply Enum.lift_of_marker S.derivative.normal (next:=Ordinal.nfp S.firstVal)
    (Ordinal.nfp_monotone S.first_normal.monotone) (Ordinal.deriv_succ _)
  · intro z e
    change Ordinal.deriv S.firstVal 0 ≤ _
    rw [Ordinal.deriv_zero_right]
    exact Ordinal.nfp_le_fp S.first_normal.monotone bot_le (initial z e).le
  intro u z pre p e
  have g := generated_of_std z.property
  rw [e] at g
  obtain ⟨a,k,h,t,r,jk,v⟩ := shift_cap hq p l pre g
  obtain ⟨x,gx,ex⟩ := (generated_iff _).mp (generated g v)
  let y : BTBMS.Std := ⟨x,gx⟩
  have ey : enc y.val = cap q k a := ex
  have fp := f (pre.trans h) t r jk ey
  have lo : rk w u < rk w y := by
    apply strict_prefix
    · rw [ey];exact h.trans (cap_prefix ..)
    rw [ey];intro eq
    have t := congrArg (fun b : Expr => b.columns.length) eq
    simp only [cap,frame,ctrl,Expr.columns,List.length_append,List.length_singleton] at t
    have := h.length_le;omega
  exact (Ordinal.nfp_le_fp S.first_normal.monotone (Order.succ_le_iff.mpr lo) fp.le).trans
    (path_le w y z (by rw [ey,e];exact v))

theorem cell_lift (ini : Lift (S.H 0).fn w i b) (s : Solid b) (l : b.columns.length+1=slot j) (ij : i < j) :
    Lift (S.H 0).fn w j (cell (slot i) j b) := by
  intro k a p t r x z e
  have m := Enum.promote (F:=S.H 0) ini s l ij p t r x z e
  have h := Ordinal.deriv_fp (S.H 0).continuous (rk w x)
  exact ((S.H 0).normal.monotone (S.H 0).next.normal.strictMono.le_apply).trans
    ((Enum.down (F:=S.H 0) h).le.trans m)

theorem promote (ini : Lift (S.H 0).fn w i b) (s : Solid b) (l : b.columns.length+1=slot j) (ij : i < j) :
    Lift (S.next.H 0).fn w j (cap (slot i) j b) := by
  rw [S.next_zero]
  intro k a;refine S.promote_of (w:=w) (.inr ⟨i,rfl,ij⟩) ?_ ?_ l
  · intro z e
    exact S.local_fixed (.inr ⟨i,rfl,ij⟩) s l (S.cell_lift ini s l ij) e
  intro u k z p t r jk e
  exact S.local_fixed (.inr ⟨i,rfl,ij.trans_le jk⟩) t r
    (S.cell_lift (Enum.extend ini ((cap_prefix ..).trans p)) t r (ij.trans_le jk)) e

end Scale

theorem initial_lift (w : GlobalWO) (n : ℕ) : Lift ((stage 1).H 0).fn w 0 (Closure.gate n) := by
  change Lift (Scale.initial.next.H 0).fn w 0 (cap 1 0 (Diag.base n))
  rw [Scale.next_zero]
  intro k a;refine Scale.initial.promote_of (b:=Diag.base n) (j:=0) (w:=w) (.inl rfl) (Closure.gate_fixed w (n:=n)) ?_ rfl
  intro u k z p t r _ e
  have pre : (handle n).columns <+: u.columns :=
    ((List.prefix_append ..).trans (List.prefix_append ..)).trans p
  apply Scale.initial.local_fixed (.inl rfl) t r _ e
  change Lift (Closure.H 0).fn w k (Fork.cap k u)
  rw [Closure.zero];exact Enum.gamma_lift w pre t r

#print axioms initial_lift
#print axioms Scale.promote
end R5Pos.Uniform
