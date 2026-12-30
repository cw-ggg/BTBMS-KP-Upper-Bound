import R5PosEnumJoint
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

open Fork (handle token chunk chunk_solid two)
open Diag (ctrl)

def base (n : ℕ) := (seed n).snoc (head 5 (token 6))
def upper (n : ℕ) := cap 0 2 (base n)

theorem generated_double (n : ℕ) : Generated (double 2 (upper n)) := by
  have r : Raw.fs (mark 4 (handle n)) 1 = some ((handle n).snoc (head 3 (token 5))) := by
    simp [Raw.fs,handle,Iter.base,token,single,head,pair,mark,run,one,locate,splice,Expr.columns,retain,Column.entries,loop,prepend,
      replace,fixed0,raise,raiseColumn,Expr.ofColumns,bump,Column.ofEntries]
  have a := hit (Fork.token_mark n) r
  have g : Generated ((handle n).snoc (head 3 (stair 5 1))) := generated a (Archive.atom a
    (.inside (.heads (by simp) (by simp [Column.entries,head,stair]))))
  have t : Raw.fs ((handle n).snoc (head 3 (stair 5 1))) 2 = some ((handle n).snoc (pile 3 3)) := rfl
  have u : Raw.fs ((handle n).snoc (pile 3 3)) 2 = some (((base n).snoc (pile 5 2)).snoc (head 7 (token 8))) := by
    simp [base,seed,Raw.fs,handle,Iter.base,token,single,head,pair,pile,run,one,locate,splice,Expr.columns,retain,Column.entries,
      loop,prepend,replace,fixed0,raise,raiseColumn,Expr.ofColumns,bump,Column.ofEntries,raised,TBMS.Native.cmp,
      expr_comparators,lexRun]
  have y := hit (hit g t) u
  have y0 : Generated ((base n).snoc (pile 5 2)) := generated y (R4Prefix.columns y (List.prefix_append ..))
  have y1 := generated y0 (clip_pile (r:=1) (by decide) (by decide) y0)
  have v : Raw.fs (mark 5 (base n)) 1 = some (((base n).snoc (pile 3 2)).snoc (head 7 (token 8))) := by
    simp [base,seed,Raw.fs,handle,Iter.base,token,single,head,pair,pile,mark,run,one,locate,splice,Expr.columns,retain,Column.entries,
      loop,prepend,replace,fixed0,raise,raiseColumn,Expr.ofColumns,bump,Column.ofEntries]
  have y2 := hit y1 v
  have y3 : Generated ((base n).snoc (pile 3 2)) := generated y2 (R4Prefix.columns y2 (List.prefix_append ..))
  have q : Raw.fs ((base n).snoc (pile 3 2)) 1 = some (((upper n).snoc (pile 7 2)).snoc (head 9 (token 10))) := by
    simp [upper,cap,ctrl,slot,base,seed,Raw.fs,handle,Iter.base,token,single,head,pair,pile,run,one,locate,splice,Expr.columns,
      retain,Column.entries,loop,prepend,replace,fixed0,raise,raiseColumn,Expr.ofColumns,bump,Column.ofEntries,raised,
      TBMS.Native.cmp,expr_comparators,lexRun]
  have y4 := hit y3 q
  exact generated y4 (R4Prefix.columns y4 (List.prefix_append ..))

theorem generated_upper (n : ℕ) : Generated (upper n) :=
  generated (generated_double n) (R4Prefix.columns (generated_double n) (List.prefix_append ..))

def omegaBase : Base where
  fn := joint
  normal := Ordinal.isNormal_derivFamily _
  pos := by
    have h := ((stage 0).continuous.monotone (show 0 ≤ joint 0 from bot_le)).trans_eq
      (Ordinal.derivFamily_fp (f:=familyD) (i:=0) (stage 0).continuous _)
    exact ((stage 0).positive 0 0).trans_le h

theorem base_solid (n : ℕ) : Solid (base n) := by
  have s : Solid (base n) := by
    obtain ⟨x,t,h⟩ := Fork.solid_handle n
    refine ⟨(x.snoc (pile 3 2)).snoc (head 5 (token 6)),by rw [base,seed,t,Expr.append_snoc,Expr.append_snoc];rfl,?_⟩
    intro c m
    rcases List.mem_append.mp m with f|f
    · rcases List.mem_append.mp f with l|l
      · exact h _ l
      obtain rfl := List.mem_singleton.mp l;simp [pile]
    obtain rfl := List.mem_singleton.mp f;simp [head]
  exact s

theorem upper_fixed (w : GlobalWO) (z : BTBMS.Std) (e : enc z.val = upper n) :
    omegaBase.diagonal (rk w z) = rk w z := by
  have ini : Lift omegaBase.fn w 0 (base n) := fun t => joint_lift w n ((List.prefix_append ..).trans t)
  exact local_fixed (F:=omegaBase) ini (base_solid n) (j:=2) rfl (by decide) e

theorem high_cofinal (w : GlobalWO) (h : θ < B w) :
    ∃ (n : ℕ) (z : BTBMS.Std), enc z.val = upper n ∧ θ < rk w z ∧ rk w z < B w ∧
      omegaBase.diagonal (rk w z) = rk w z := by
  letI := w
  obtain ⟨n,x,e,l,_,_⟩ := cofinal w h
  obtain ⟨u,g,t⟩ := (generated_iff _).mp (generated_upper n)
  let y : BTBMS.Std := ⟨u,g⟩
  refine ⟨n,y,t,?_,Ordinal.typein_lt_type _ y,upper_fixed w y t⟩
  apply l.trans_le
  apply path_le;apply R4Prefix.columns (generated_of_std y.property)
  rw [show enc y.val = upper n from t,e]
  exact ((List.prefix_append ..).trans (List.prefix_append ..)).trans (List.prefix_append ..)

theorem high_strict (w : GlobalWO) (h : θ < B w) : Ordinal.nfp omegaBase.diagonal (Order.succ θ) < B w := by
  obtain ⟨_,_,_,l,u,f⟩ := high_cofinal w h
  exact (Ordinal.nfp_le_fp omegaBase.continuous.monotone (Order.succ_le_iff.mpr l) f.le).trans_lt u

theorem joint_strict (w : GlobalWO) (h : θ < B w) : Ordinal.nfp joint (Order.succ θ) < B w := by
  obtain ⟨_,_,_,l,u,f⟩ := high_cofinal w h
  exact (Ordinal.nfp_le_fp omegaBase.normal.monotone (Order.succ_le_iff.mpr l) (down (F:=omegaBase) f).le).trans_lt u

theorem high_closed (w : GlobalWO) (h : θ < B w) {α : Ordinal.{0}} (t : α < B w) :
    omegaBase.level θ α < B w := by
  obtain ⟨_,_,_,l,u,f⟩ := high_cofinal w (max_lt h t)
  obtain ⟨r,q⟩ := max_lt_iff.mp l
  exact ((omegaBase.regular θ).strictMono q).trans_eq
    ((congrArg (omegaBase.level θ) f.symm).trans ((omegaBase.fp r).trans f)) |>.trans u

theorem joint_closed (w : GlobalWO) (h : θ < B w) : joint θ < B w := by
  change omegaBase.fn θ < _
  rw [←omegaBase.zero];exact high_closed w (Vertical.pos w) h

#print axioms high_cofinal
#print axioms joint_strict
#print axioms joint_closed
end R5Pos.Enum
