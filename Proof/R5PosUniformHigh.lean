import R5PosUniformJoint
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
open Closure (gate)

def base (n : ℕ) := (seed n).snoc (head 7 (token 8))
def upper (n : ℕ) := cap 3 3 (base n)
def high (n : ℕ) := double 3 (upper n)

theorem generated_high (n : ℕ) : Generated (high n) := by
  have r : Raw.fs (mark 4 (handle n)) 3 = some ((gate n).snoc (head 3 (token 7))) := by
    simp [gate,frame,ctrl,Diag.base,Raw.fs,handle,Iter.base,token,single,head,pair,mark,run,one,locate,splice,
      Expr.columns,retain,Column.entries,loop,prepend,replace,fixed0,raise,raiseColumn,Expr.ofColumns,bump,Column.ofEntries]
  have a := hit (Fork.token_mark n) r
  have g : Generated ((gate n).snoc (head 3 (stair 7 1))) := generated a (Archive.atom a
    (.inside (.heads (by simp) (by simp [Column.entries,head,stair]))))
  have y := hit g (show Raw.fs _ 2 = some ((gate n).snoc (pile 3 3)) from rfl)
  have e : Raw.fs ((gate n).snoc (pile 3 3)) 2 = some (frame 11 (((frame 7 (seed n)).snoc
      (head 7 (token 10))).snoc (pile 7 2)) |>.snoc (head 11 (token 14))) := by
    simp [gate,seed,double,frame,ctrl,slot,Diag.base,Raw.fs,token,single,head,pile,run,one,locate,splice,
      Expr.columns,retain,Column.entries,loop,prepend,replace,fixed0,raise,raiseColumn,Expr.ofColumns,bump,
      Column.ofEntries,raised,TBMS.Native.cmp,expr_comparators,lexRun]
  have z := hit y e
  have t : Generated ((base n).snoc (head 7 (token 9))) := generated z (R4Prefix.columns z
    (by exact ⟨[_,_,_,_,_],rfl⟩))
  have u : Generated (mark 7 (base n)) := generated t (Archive.atom t (.inside (.columns List.nil_prefix)))
  have v : Raw.fs (mark 7 (base n)) 1 = some (((base n).snoc (pile 3 2)).snoc (head 9 (token 10))) := by
    simp [base,mark,gate,seed,double,frame,ctrl,slot,Diag.base,Raw.fs,token,single,head,pile,run,one,locate,splice,
      Expr.columns,retain,Column.entries,loop,prepend,replace,fixed0,raise,raiseColumn,Expr.ofColumns,bump,Column.ofEntries]
  have w := hit u v
  have p : Generated ((base n).snoc (pile 3 2)) := generated w (R4Prefix.columns w (List.prefix_append ..))
  have d : Raw.fs ((base n).snoc (pile 3 2)) 1 = some ((high n).snoc (head 13 (token 14))) := by
    simp [high,upper,cap,base,gate,seed,double,frame,ctrl,slot,Diag.base,Raw.fs,token,single,head,pile,run,one,locate,splice,
      Expr.columns,retain,Column.entries,loop,prepend,replace,fixed0,raise,raiseColumn,Expr.ofColumns,bump,
      Column.ofEntries,raised,TBMS.Native.cmp,expr_comparators,lexRun]
  exact generated (hit p d) (R4Prefix.columns (hit p d) (List.prefix_append ..))

theorem base_solid (n : ℕ) : Solid (base n) :=
  snoc_solid (snoc_solid (cap_solid 1 0 (b:=Diag.base n) (solid_row (n+1) 0)) (by simp [pile])) (by simp [head])

theorem high_lift (w : GlobalWO) (n : ℕ) : Lift ((later 1).H 0).fn w 3 (upper n) := by
  intro k a
  refine (later 0).promote (i:=0) (w:=w) ?_ (base_solid n) rfl (by decide)
  rw [later,Scale.start]
  exact fun t => joint_lift w n ((List.prefix_append ..).trans t)

#print axioms generated_high
#print axioms high_lift
end R5Pos.Uniform
