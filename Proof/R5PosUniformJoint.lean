import R5PosUniformShift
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
open Enum (double)

def jointBase : Base where
  fn := Ordinal.derivFamily E
  normal := Ordinal.isNormal_derivFamily _
  pos := by
    have h := Ordinal.derivFamily_fp (f:=E) (i:=0) (stage 0).first_normal 0
    exact ((stage 0).H _).pos.trans_eq h

noncomputable def later : ℕ → Scale
  | 0 => Scale.ofBase jointBase
  | m+1 => (later m).next

abbrev laterE (m : ℕ) := (later m).firstVal
abbrev laterNext (a : Ordinal.{0}) := Ordinal.nfpFamily laterE (Order.succ a)

theorem joint_lift (w : GlobalWO) (n : ℕ) : Lift jointBase.fn w 0 (seed n) := by
  apply Enum.lift_of_marker (Ordinal.isNormal_derivFamily E) (next:=Ordinal.nfpFamily E) _
    (Ordinal.derivFamily_succ _)
  · intro z e
    rw [Ordinal.derivFamily_zero]
    exact Ordinal.nfpFamily_le_fp (fun j => (stage j).first_normal.monotone) bot_le (fun j => (uniform_seed w z e j).le)
  · intro u z q p e
    have g := generated_of_std z.property
    rw [e] at g
    obtain ⟨a,k,h,t,r,_,v⟩ := shift_double (a:=Diag.base n) (j:=0) (.inl rfl) p rfl q g
    obtain ⟨x,gx,ex⟩ := (generated_iff _).mp (generated g v)
    let y : BTBMS.Std := ⟨x,gx⟩
    have ey : enc y.val = double k (cap 1 k a) := ex
    have hb : (handle n).columns <+: a.columns :=
      ((((List.prefix_append ..).trans (List.prefix_append ..)).trans (List.prefix_append ..)).trans q).trans h
    have ini : Lift ((stage 1).H 0).fn w k (cap 1 k a) := by
      change Lift (Scale.initial.next.H 0).fn w k (cap 1 k a)
      rw [Scale.next_zero]
      intro d b
      refine Scale.initial.promote_of (b:=a) (j:=k) (w:=w) (.inl rfl) ?_ ?_ r
      · intro z e
        apply Scale.initial.local_fixed (.inl rfl) t r _ e
        change Lift (Closure.H 0).fn w k (Fork.cap k a)
        rw [Closure.zero];exact Enum.gamma_lift w hb t r
      intro b i z pre s l _ e
      apply Scale.initial.local_fixed (.inl rfl) s l _ e
      change Lift (Closure.H 0).fn w i (Fork.cap i b)
      rw [Closure.zero];exact Enum.gamma_lift w ((hb.trans (cap_prefix ..)).trans pre) s l
    have fp := double_fixed stage (fun _ => rfl) (n:=1) ini t r y ey
    have lo : rk w u < rk w y := by
      apply strict_prefix
      · rw [ey];exact (h.trans (cap_prefix ..)).trans (List.prefix_append ..)
      rw [ey];intro eq
      have u0 := congrArg (fun b : Expr => b.columns.length) eq
      simp only [double,cap,frame,ctrl,Expr.columns,List.length_append,List.length_singleton] at u0
      have := h.length_le;omega
    exact (Ordinal.nfpFamily_le_fp (fun j => (stage j).first_normal.monotone) (Order.succ_le_iff.mpr lo)
      (fun j => (fp j).le)).trans (path_le w y z (by rw [ey,e];exact v))
  intro u v l
  exact Ordinal.nfpFamily_le_fp (fun j => (stage j).first_normal.monotone) (l.trans (Ordinal.le_nfpFamily _ _))
    (fun j => (Ordinal.nfpFamily_fp (f:=E) (i:=j) (stage j).first_normal _).le)

#print axioms joint_lift
end R5Pos.Uniform
