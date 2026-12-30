import R5PosUniformTower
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

def seed (n : ℕ) := double 0 (gate n)

theorem seed_std (n : ℕ) : Generated (seed n) := by
  have r : Raw.fs (mark 4 (handle n)) 3 = some ((gate n).snoc (head 3 (token 7))) := by
    simp [gate,frame,ctrl,Diag.base,Raw.fs,handle,Iter.base,token,single,head,pair,mark,run,one,locate,splice,
      Expr.columns,retain,Column.entries,loop,prepend,replace,fixed0,raise,raiseColumn,Expr.ofColumns,bump,Column.ofEntries]
  have a := hit (Fork.token_mark n) r
  have g : Generated ((gate n).snoc (head 3 (stair 7 1))) := generated a (Archive.atom a
    (.inside (.heads (by simp) (by simp [Column.entries,head,stair]))))
  exact hit g (show Raw.fs _ 1 = some (seed n) from rfl)

theorem uniform_seed (w : GlobalWO) (z : BTBMS.Std) (e : enc z.val = seed n) (j : ℕ) : E j (rk w z) = rk w z :=
  double_fixed stage (fun _ => rfl) (q:=1) (n:=1) (b:=Diag.base n) (i:=0) (w:=w) (fun t => initial_lift w n t)
    (solid_row (n+1) 0) rfl z e j

theorem cofinal (w : GlobalWO) (h : α < B w) :
    ∃ (n : ℕ) (z : BTBMS.Std), enc z.val = seed n ∧ α < rk w z ∧ rk w z < B w ∧
      ∀ j, E j (rk w z) = rk w z := by
  letI := w
  obtain ⟨n,x,e,l,_,_⟩ := Closure.gate_cofinal w h
  obtain ⟨u,g,t⟩ := (generated_iff _).mp (seed_std n)
  let y : BTBMS.Std := ⟨u,g⟩
  refine ⟨n,y,t,l.trans_le ?_,Ordinal.typein_lt_type _ y,uniform_seed w y t⟩
  apply path_le;apply R4Prefix.columns (generated_of_std y.property)
  rw [show enc y.val = seed n from t,e];exact List.prefix_append ..

abbrev next (a : Ordinal.{0}) := Ordinal.nfpFamily E (Order.succ a)

theorem strict (w : GlobalWO) (h : α < B w) : next α < B w := by
  obtain ⟨_,_,_,l,u,f⟩ := cofinal w h
  exact (Ordinal.nfpFamily_le_fp (fun i => (stage i).first_normal.monotone) (Order.succ_le_iff.mpr l)
    (fun j => (f j).le)).trans_lt u

#print axioms uniform_seed
#print axioms cofinal
#print axioms strict
end R5Pos.Uniform
