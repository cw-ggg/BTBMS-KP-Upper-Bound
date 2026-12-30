import R5PosUniformHigh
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

theorem high_fixed (w : GlobalWO) (z : BTBMS.Std) (e : enc z.val = high n) (j : ℕ) : laterE j (rk w z) = rk w z :=
  double_fixed later (fun _ => rfl) (q:=3) (n:=1) (b:=base n) (i:=3) (w:=w) (fun t => high_lift w n t)
    (base_solid n) rfl z e j

theorem first_fixed {x : Ordinal.{0}} (f : laterE 0 x = x) : jointBase.fn x = x := by
  have u := (later 0).diag_of_first f (((later 0).H x).pos.trans_eq f)
  rw [Scale.diag,later,Scale.start] at u
  exact Enum.down (F:=jointBase) u

theorem before {x : Ordinal.{0}} (f : laterE 0 x = x) : Joint x := by
  have u := first_fixed f
  intro i
  exact (congrArg (E i) u.symm).trans ((Ordinal.derivFamily_fp (f:=E) (i:=i) (stage i).first_normal _).trans u)

theorem bracket (w : GlobalWO) (n : ℕ) : ∃ z : BTBMS.Std, enc z.val = high n ∧
    rk w (point (n+2)) < rk w z ∧ rk w z < rk w (point (n+3)) ∧ Joint (rk w z) ∧
    jointBase.fn (rk w z) = rk w z ∧ ∀ i, laterE i (rk w z) = rk w z := by
  obtain ⟨y,g,e⟩ := (generated_iff _).mp (generated_high n)
  let z : BTBMS.Std := ⟨y,g⟩
  have t : enc z.val = high n := e
  have f := high_fixed w z t
  refine ⟨z,t,?_,(decode w z (n+3)).mpr ?_,before (f 0),first_fixed (f 0),f⟩
  · obtain ⟨u,r,l,_⟩ := between_seed w n
    apply l.trans_le;apply path_le;apply R4Prefix.columns (generated_of_std z.property)
    rw [t,r];exact ((List.prefix_append ..).trans (cap_prefix 3 3 (base n))).trans (List.prefix_append ..)
  rw [t,index,depth_head,tail,TBMSY.Band.list_columns]
  change count 1 (head 1 (stair 2 (n+2))) ≤ _
  simp [head,count,depth_stair]

theorem later_bound (w : GlobalWO) (n : ℕ) (h : α ≤ rk w (point (n+2))) :
    laterNext α < rk w (point (n+3)) := by
  obtain ⟨_,_,l,u,_,_,f⟩ := bracket w n
  exact (Ordinal.nfpFamily_le_fp (fun i => (later i).first_normal.monotone)
    (Order.succ_le_iff.mpr (h.trans_lt l)) (fun j => (f j).le)).trans_lt u

theorem later_strict (w : GlobalWO) (h : α < B w) : laterNext α < B w := by
  letI := w
  obtain ⟨n,l⟩ := large w h
  have k : rk w (point (n+1)) < rk w (point (n+2)) :=
    (Ordinal.typein_lt_typein BTBMS.Std.lt).mpr (seed_strict (by omega : n+2<n+3))
  exact (later_bound w n (l.trans k).le).trans (Ordinal.typein_lt_type _ _)

theorem all_fixed (w : GlobalWO) : Joint (B w) ∧ jointBase.fn (B w) = B w ∧ ∀ i, laterE i (B w) = B w := by
  have t (i : ℕ) : laterE i (B w) = B w := by
    have e : B w = ⨆ a : Set.Iio (B w), laterNext a.val := by
      refine le_antisymm (le_of_forall_lt fun a h => ?_) (Ordinal.iSup_le fun j => (later_strict w j.property).le)
      exact (Order.succ_le_iff.mp (Ordinal.le_nfpFamily laterE (Order.succ a))).trans_le (Ordinal.le_iSup (fun t : Set.Iio (B w) => laterNext t.val) ⟨a,h⟩)
    letI : Nonempty (Set.Iio (B w)) := ⟨⟨0,Vertical.pos w⟩⟩
    rw [e,laterE,(later i).first_normal.map_iSup Ordinal.bddAbove_of_small]
    exact iSup_congr fun _ => Ordinal.nfpFamily_fp (f:=laterE) (i:=i) (later i).first_normal _
  exact ⟨before (t 0),first_fixed (t 0),t⟩

#print axioms bracket
#print axioms later_bound
#print axioms later_strict
#print axioms all_fixed
end R5Pos.Uniform
