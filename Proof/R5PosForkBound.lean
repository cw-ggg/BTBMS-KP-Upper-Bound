import R5PosForkRead
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
namespace R5Pos.Fork
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep
open scoped Ordinal
open OrdinalBridge.TbmsLower (phi phi_normal lower)
open OrdinalBridge.TbmsLower.Beyond (gamma diag diag_normal gamma_eq)
open Vertical (predecessor empty_rank child pack start descend cover_all bp image)
open Diag (ctrl)
open Limit (lower_bound)
open Zeta (slot)
variable {j n : ℕ} {b x y : Expr} {z : BTBMS.Std} {α θ : Ordinal.{0}}

theorem step (l : b.columns.length+1=slot j) (g : Generated y) (u : Raw.Step x y) :
    Raw.Step (wrap j b x) (wrap j b y) := by
  obtain ⟨ne,i,t⟩ := u
  refine ⟨by simp [wrap,pack],?_⟩
  cases y with
  | nil => contradiction
  | snoc y c =>
    cases c with
    | nil =>
      rw [Raw.fs,run] at t
      obtain rfl := Option.some.inj t
      exact ⟨0,start (b:=ctrl 1 b) (by simp [ctrl,Expr.columns,l]) 0 y⟩
    | snoc c v h => exact ⟨i,child g l t 1⟩

theorem lift_path (l : b.columns.length+1=slot j) (g : Generated y) (p : Path x y) :
    Path (wrap j b x) (wrap j b y) := by
  induction p with
  | refl => exact .refl
  | tail _ h ih => exact (ih (generated g (.single h))).tail (step l g h)

theorem table (w : GlobalWO) (s0 : Solid b) (len : b.columns.length+1=slot j) (e : enc z.val = cap j b) :
    ∃ s : ℕ → BTBMS.Std, (∀ m, enc (s m).val = nest j b (m+1)) ∧
      (∀ m, rk w (s m) < rk w z) ∧ rk w z = ⨆ m, rk w (s m) := by
  letI := w
  have g := generated_of_std z.property
  rw [e] at g
  have gb := generated g (R4Prefix.columns g (show b.columns <+: (cap j b).columns from
    (List.prefix_append ..).trans (List.prefix_append ..)))
  choose s h using children z
  refine ⟨s,fun m => Option.some.inj ((h m).symm.trans (by rw [e,read gb s0 len])),?_,limit_eq w z e s h⟩
  intro m
  exact (Ordinal.typein_lt_typein BTBMS.Std.lt).mpr ((lt_iff _ _).mp (fs_lt
    (generated_of_std z.property) (by rw [e];simp [cap]) (h m)))

theorem successor_lt (w : GlobalWO) (e : enc z.val = cap j b) (lt : α < rk w z) :
    Order.succ α < rk w z := by
  apply lt_of_le_of_ne (Order.succ_le_iff.mpr lt)
  intro f
  obtain ⟨x,h,_⟩ := predecessor w z f.symm
  rw [e,cap,head] at h
  have a := (Expr.snoc.inj h).2
  cases a

theorem return_path (w : GlobalWO) (s0 : Solid b) (len : b.columns.length+1=slot j) (e : enc z.val = cap j b) (a : BTBMS.Std) (lt : rk w a < rk w z) :
    ∃ t : BTBMS.Std, Path (wrap j b (enc a.val)) (enc t.val) ∧ rk w t < rk w z := by
  letI := w
  obtain ⟨s,h,u,v⟩ := table w s0 len e
  rw [v,Ordinal.lt_iSup_iff] at lt
  obtain ⟨m,k⟩ := lt
  refine ⟨s (m+1),?_,u _⟩
  rw [h,nest,←h]
  exact lift_path len (generated_of_std (s m).property)
    (between w (s m) a ((Ordinal.typein_lt_typein BTBMS.Std.lt).mp k))

theorem local_bound (w : GlobalWO) (ini : ∀ x, Limit.Lift w 1 j (wrap j b x)) (s0 : Solid b) (len : b.columns.length+1=slot j) (e : enc z.val = cap j b) (h : α < rk w z) (pos : 0 < α) :
    Ordinal.nfpFamily (lower (1+ω^α)) 0 < rk w z := by
  letI := w
  have l := successor_lt w e h
  obtain ⟨a,ea⟩ := Ordinal.typein_surj BTBMS.Std.lt (l.trans (Ordinal.typein_lt_type _ _))
  obtain ⟨d,eb,fb⟩ := predecessor w a ea
  have nz : enc d.val ≠ .nil := fun r => pos.ne ((empty_rank w d r).symm.trans fb)
  obtain ⟨y,p,r⟩ := return_path w s0 len e a (ea.trans_lt l)
  rw [eb] at p
  have q : Path (pack 1 (slot j) (enc d.val) 2 b) (enc y.val) :=
    (Relation.ReflTransGen.single (show Raw.Step _ (wrap j b ((enc d.val).snoc .nil)) from
      ⟨by simp [wrap,pack],1,start (b:=ctrl 1 b) (by simp [ctrl,Expr.columns,len]) 1 _⟩)).trans p
  have t := descend len (.inr nz) (generated_of_std d.property) (by decide) (generated (generated_of_std y.property) q)
  rw [←fb]
  apply lt_of_le_of_lt _ r
  rw [show slot j+2=slot (j+1) by unfold slot;omega] at t
  apply cover_all w d (i:=j) (j:=j+1) (b:=wrap j b (enc d.val)) (ini _)
    (bp s0 _ _ _ _) (by simp [wrap,pack,ctrl,Expr.columns,slot];unfold slot at len;omega)
    (by omega) y (t.trans q)
  exact fun _ _ _ _ _ => bot_le

theorem local_closed (w : GlobalWO) (ini : ∀ x, Limit.Lift w 1 j (wrap j b x)) (s0 : Solid b) (len : b.columns.length+1=slot j) (e : enc z.val = cap j b) (lt : θ < rk w z) :
    diag θ < rk w z := by
  have h := local_bound w ini s0 len e (successor_lt w e lt) (Order.bot_lt_succ θ)
  have i : θ < 1+ω^Order.succ θ := (Order.lt_succ θ).trans_le
    ((Ordinal.right_le_opow _ Ordinal.one_lt_omega0).trans le_add_self)
  exact lt_of_le_of_lt (((phi_normal θ).monotone bot_le).trans_eq
    (Ordinal.nfpFamily_fp (f:=lower (1+ω^Order.succ θ)) (i:=⟨θ,i⟩) (phi_normal _) _)) h

theorem fixed (w : GlobalWO) (ini : ∀ x, Limit.Lift w 1 j (wrap j b x)) (s0 : Solid b) (len : b.columns.length+1=slot j) (e : enc z.val = cap j b) : diag (rk w z) = rk w z := by
  obtain ⟨s,_,u,v⟩ := table w s0 len e
  apply le_antisymm _ diag_normal.strictMono.le_apply
  conv => lhs;rhs; rw [v]
  rw [diag_normal.map_iSup Ordinal.bddAbove_of_small]
  exact Ordinal.iSup_le fun m => (local_closed w ini s0 len e (u m)).le

theorem local_fixed (w : GlobalWO) (e : enc z.val = handle n) : diag (rk w z) = rk w z :=
  fixed w (j:=0) (b:=Diag.base n) (fun x => by
    intro _ _;exact Diag.general w n (image 4 x)) (solid_row (n+1) 0) rfl e

theorem cofinal (w : GlobalWO) (h : α < B w) :
    ∃ (n : ℕ) (z : BTBMS.Std), enc z.val = handle n ∧ α < rk w z ∧
      diag (rk w z) = rk w z ∧ rk w z < B w := by
  letI := w
  obtain ⟨n,l⟩ := large w h
  obtain ⟨u,g,e⟩ := (generated_iff _).mp (generated_handle n)
  let y : BTBMS.Std := ⟨u,g⟩
  refine ⟨n,y,e,?_,local_fixed w (z:=y) e,Ordinal.typein_lt_type _ y⟩
  have t : rk w (point (n+1)) < rk w (point (n+2)) :=
    (Ordinal.typein_lt_typein BTBMS.Std.lt).mpr (seed_strict (by omega : n+2<n+3))
  apply (l.trans t).trans_le
  apply path_le;apply R4Prefix.columns (generated_of_std y.property)
  rw [show enc y.val = handle n from e,show enc (point (n+2)).val = Diag.base n from enc_seed (n+3)]
  exact (List.prefix_append ..).trans (List.prefix_append ..)

theorem strict (w : GlobalWO) (h : α < B w) : gamma α < B w := by
  obtain ⟨_,_,_,l,f,u⟩ := cofinal w h
  rw [gamma_eq]
  exact (Ordinal.nfp_le_fp diag_normal.monotone (Order.succ_le_iff.mpr l) f.le).trans_lt u

#print axioms local_fixed
#print axioms strict
end R5Pos.Fork
