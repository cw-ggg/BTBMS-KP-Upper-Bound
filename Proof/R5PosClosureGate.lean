import R5PosClosureStart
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

def gate (n : ℕ) := (frame 3 (ctrl 1 (Diag.base n))).snoc (head 3 (token 6))

theorem gate_std (n : ℕ) : Generated (gate n) := by
  have s : Raw.fs (mark 4 (handle n)) 2 = some (gate n) := by
    simp [gate,frame,ctrl,Diag.base,Raw.fs,handle,Iter.base,token,single,head,pair,mark,run,one,locate,splice,
      Expr.columns,retain,Column.entries,loop,prepend,replace,fixed0,raise,raiseColumn,Expr.ofColumns,bump,Column.ofEntries]
  exact hit (Fork.token_mark n) s

def stack (n m : ℕ) : Expr := Nat.rec (motive:=fun _ => Expr) .nil (fun _ x => embed n x) m

theorem push (n m : ℕ) : stack n (m+1) = embed n (stack n m) := rfl

def trim (n : ℕ) := (frame 3 (ctrl 1 (single (head 1 (stair 2 (n+2)))))).snoc (head 3 (token 6))

theorem adjust (n d : ℕ) : raise 1 d (stair 2 (n+2)) = raise 0 d (stair 2 (n+2)) := by
  have t := raise_pos d (point (n+2)).val
  rw [show enc (point (n+2)).val = limitChild (n+3) from enc_seed (n+3),limitChild,stair,Expr.append_snoc,
    Expr.append_nil,raise,raise,raiseColumn,raiseColumn] at t
  exact (Column.snoc.inj (Expr.snoc.inj t).2).2.2

theorem loop_eq (n i m : ℕ) : loop (Fork.focus 6) (trim n) [] i m = (image ((i+1)*6) (stack n m)).columns := by
  induction m using Nat.rec generalizing i with
  | zero => rfl
  | succ m ih =>
    rw [loop,ih,prepend,if_neg (by simp [trim]),push]
    have s := shift (stack n m) ((i+1)*6) (r:=0) (v:=6) (by omega)
    rw [show 6+(i+1)*6=(i+1+1)*6 by omega] at s
    have eq (x : Expr) : Expr.ofColumns x.columns = x := cols_inj (TBMSY.Band.list_columns _)
    change _ = (image _ ((frame 3 (ctrl 1 (Diag.base n))).snoc (head 3 (image 6 (stack n m))))).columns
    simp only [Fork.focus,trim,frame,ctrl,Diag.base,token,single,one,replace,head,Column.entries,Expr.columns,
      raise,raiseColumn,Column.ofEntries,app,Vertical.col,s,adjust,Nat.add_sub_cancel]
    simp [raised,bump,raise,eq,show 6+i*6=(i+1)*6 by omega]
    rfl

theorem read_gate (n m : ℕ) : Raw.fs (gate n) m = some (stack n (m+1)) := by
  have q : Raw.fs (gate n) m = some (replace 0 0 (loop (Fork.focus 6) (trim n) [] 0 m) 1 (gate n)) := by
    rw [gate,head,Raw.fs,run,Nat.zero_add,token,single,head,locate,locate]
    change splice 0 (gate n) (Fork.focus 6) m = _
    rw [splice,if_neg (by simp [Fork.focus,gate,Expr.columns])]
    have e : (gate n).columns = Column.nil :: (trim n).columns := rfl
    dsimp only [Fork.focus]
    rw [e];simp only [Nat.sub_zero,List.drop_succ_cons,List.drop_zero,
      show Expr.ofColumns (trim n).columns = trim n from cols_inj (TBMSY.Band.list_columns _)]
    rw [if_neg (by simp [trim])];simp [Column.entries,retain];rfl
  rw [q,loop_eq,push,Option.some.injEq]
  have eq (x : Expr) : Expr.ofColumns x.columns = x := cols_inj (TBMSY.Band.list_columns _)
  change _ = (frame 3 (ctrl 1 (Diag.base n))).snoc (head 3 (image 6 (stack n m)))
  simp [gate,token,single,head,replace,fixed0,raiseColumn,Expr.columns,bump,eq]

#print axioms read_gate
end R5Pos.Closure
