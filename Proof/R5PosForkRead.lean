import R5PosDiagExclusion
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
namespace R5Pos.Fork
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep
open Vertical (embed image shift app col)

def handle (n : ℕ) := Iter.base (stair 2 (n+2)) (single ((head 4 .nil).snoc 1 .nil))

theorem extended (n : ℕ) : Generated (Iter.base (stair 2 (n+2)) (mark 5 (single ((head 4 .nil).snoc 1 .nil)))) := by
  let h := stair 2 (n+2)
  have a := Iter.base_gen (n+1)
  have g : Generated (Iter.base h (stair 4 2)) :=
    generated a (Archive.atom a (.inside (.inside (.inside (.columns List.nil_prefix)))))
  let r := head 4 .nil
  let F := fun i => Iter.base h (single (r.snoc i .nil))
  have f : Raw.fs (Iter.base h (stair 4 2)) 1 = some (F 4) := rfl
  have k : Raw.fs (F 4) 1 = some (F 3) := by
    simp [Raw.fs,Iter.base,F,r,single,head,pair,run,one,locate,splice,Raw.above,Expr.columns,retain,Column.entries,loop,prepend,
      replace,fixed0,raise,raiseColumn,Expr.ofColumns,bump,Column.ofEntries,raised,TBMS.Native.cmp,
      expr_comparators,lexRun,insertHigh]
  have e : Raw.fs (F 3) 1 = some (Iter.base h (mark 5 (single (r.snoc 1 .nil)))) := by
    simp [Raw.fs,Iter.base,F,r,single,head,pair,mark,run,one,locate,splice,Raw.above,Expr.columns,retain,Column.entries,loop,prepend,
      replace,fixed0,raise,raiseColumn,Expr.ofColumns,bump,Column.ofEntries,raised,TBMS.Native.cmp,
      expr_comparators,lexRun]
  have v := hit (hit (hit g f) k) e
  exact v

theorem generated_handle (n : ℕ) : Generated (handle n) :=
  generated (extended n) (Archive.atom (extended n) (.inside (.columns (List.prefix_append ..))))

open Zeta (slot)
open Diag (ctrl)
variable {b : Expr} {j : ℕ}

def token (v : ℕ) := single ((head v .nil).snoc 1 .nil)
def cap (j : ℕ) (b : Expr) := (ctrl 1 b).snoc (head (slot j) (token (slot j+1)))
noncomputable def wrap (j : ℕ) (b x : Expr) := Vertical.pack 1 (slot j) x 1 b
noncomputable def nest (j : ℕ) (b : Expr) : ℕ → Expr
  | 0 => .nil
  | m+1 => wrap j b (nest j b m)

def focus (v : ℕ) : Focus := ⟨1,v+1,head v .nil,1,false⟩

theorem nested_loop (h : Expr) (f : Full h) (ep : ∀ d, raise 1 d h = raise 0 d h) (j i m : ℕ) :
    let v := slot j+1
    loop (focus v) (cap j h) [] i m = (image ((i+1)*v) (nest j (one.append h) m)).columns := by
  let v := slot j+1
  have u (d : ℕ) : (image d (one.append h)).columns = head d .nil :: (raise 0 d h).columns := by
    rw [Vertical.cols,Expr.columns_append,List.map_append,raised_columns]
    have e : h.columns.map (Vertical.col d) = h.columns.map (raiseColumn 0 d) := by
      apply List.map_congr_left
      intro c hc
      have n := f c hc
      cases c <;> first | contradiction | rfl
    rw [e];rfl
  dsimp only
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    rw [loop,ih,prepend,if_neg (by simp [cap]),nest,wrap,Vertical.pack,Vertical.bunch,
      Vertical.bunch,Diag.ctrl,app,app]
    have s := shift (nest j (one.append h) m) ((i+1)*v) (r:=0) (v:=v) (by omega)
    rw [show v+(i+1)*v=(i+1+1)*v by rw [Nat.succ_mul (i+1),Nat.add_comm]] at s
    have eq (x : Expr) : Expr.ofColumns x.columns = x := cols_inj (TBMSY.Band.list_columns _)
    unfold v at s
    simp only [focus,cap,ctrl,token,single,replace,head,Column.entries,Expr.columns,
      raise,raiseColumn,Column.ofEntries,Vertical.col,s,u,ep,Nat.add_sub_cancel]
    simp [raised,bump,raise,eq,
      show ¬slot j < 1 by unfold slot;omega,show slot j+1+i*(slot j+1)=(i+1)*(slot j+1) by
        rw [Nat.succ_mul,Nat.add_comm]]

theorem read (g : Generated b) (s : Solid b) (l : b.columns.length+1=slot j) (m : ℕ) :
    Raw.fs (cap j b) m = some (nest j b (m+1)) := by
  obtain ⟨h,e,u⟩ := s
  have ep (i : ℕ) : raise 1 i h = raise 0 i h := by
    have z : raise 1 i b = raise 0 i b := by
      obtain ⟨x,_,rfl⟩ := (generated_iff _).mp g
      exact raise_pos i x
    apply cols_inj
    have t := congrArg Expr.columns z
    rw [e,raised_columns,raised_columns,Expr.columns_append,List.map_append,List.map_append,
      ← raised_columns h,← raised_columns h] at t
    exact (List.cons.inj t).2
  let v := slot j+1
  have q : Raw.fs (cap j b) m = some (replace 0 0 (loop (focus v) (cap j h) [] 0 m) 1 (cap j b)) := by
    have a : (ctrl 1 b).columns.length = slot j := by simp [ctrl,Expr.columns,l]
    rw [cap,head,Raw.fs,run,Nat.zero_add,a,token,single,head,locate,locate]
    change splice 0 (cap j b) (focus v) m = _
    rw [splice,if_neg (by simp only [focus,cap,Expr.columns,List.length_append,List.length_singleton,a,v];omega)]
    have r : (cap j b).columns = Column.nil :: (cap j h).columns := by
      rw [e,cap,ctrl,←Expr.append_snoc,←Expr.append_snoc,Expr.columns_append];rfl
    dsimp only [focus]
    rw [r];simp only [Nat.sub_zero,List.drop_succ_cons,List.drop_zero,
      show Expr.ofColumns (cap j h).columns = cap j h from cols_inj (TBMSY.Band.list_columns _)]
    rw [if_neg (by simp [cap])];simp [Column.entries,retain];rfl
  rw [q,e,nested_loop h u ep,nest,wrap,Vertical.pack,Vertical.bunch,Vertical.bunch,Option.some.injEq]
  have eq (x : Expr) : Expr.ofColumns x.columns = x := cols_inj (TBMSY.Band.list_columns _)
  simp [cap,token,single,head,replace,fixed0,raiseColumn,Expr.columns,bump,eq]

#print axioms generated_handle
#print axioms read
end R5Pos.Fork
