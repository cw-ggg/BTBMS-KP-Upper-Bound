import R5PosUniformGain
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

open Fork (focus)
def cap (q j : ℕ) (b : Expr) := (frame (slot j) (ctrl q b)).snoc (head (slot j) (token (slot j+3)))
def wrap (q j : ℕ) (b x : Expr) := pack q (slot j) x 1 b
noncomputable def nest (q j : ℕ) (b : Expr) : ℕ → Expr
  | 0 => .nil
  | m+1 => wrap q j b (nest q j b m)

theorem nested_loop (h : Expr) (f : Full h) (ep : ∀ d, raise 1 d h = raise 0 d h) (q j i m : ℕ) (pq : 1 ≤ q) :
    let v := slot j+3
    loop (focus v) (cap q j h) [] i m = (image ((i+1)*v) (nest q j (one.append h) m)).columns := by
  let v := slot j+3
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
    rw [loop,ih,prepend,if_neg (by simp [cap]),nest,wrap,pack,Closure.bunch_succ,
      show bunch (slot j) (nest q j (one.append h) m) 0 = .nil from rfl,frame,Diag.ctrl,app,app,app,app]
    have s := shift (nest q j (one.append h) m) ((i+1)*v) (r:=0) (v:=v) (by omega)
    rw [show v+(i+1)*v=(i+1+1)*v by rw [Nat.succ_mul (i+1),Nat.add_comm]] at s
    have eq (x : Expr) : Expr.ofColumns x.columns = x := cols_inj (TBMSY.Band.list_columns _)
    unfold v at s
    simp only [Fork.focus,cap,frame,ctrl,token,single,replace,head,Column.entries,Expr.columns,
      raise,raiseColumn,Column.ofEntries,Vertical.col,s,u,ep,Nat.add_sub_cancel]
    simp [raised,bump,raise,eq,
      show ¬q < 1 by omega,show ¬slot j < 1 by unfold slot;omega,show slot j+3+i*(slot j+3)=(i+1)*(slot j+3) by
        rw [Nat.succ_mul,Nat.add_comm]]

theorem read (q : ℕ) (pq : 1 ≤ q) (g : Generated b) (s : Solid b) (l : b.columns.length+1=slot j) (m : ℕ) :
    Raw.fs (cap q j b) m = some (nest q j b (m+1)) := by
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
  let v := slot j+3
  have qr : Raw.fs (cap q j b) m = some (replace 0 0 (loop (focus v) (cap q j h) [] 0 m) 1 (cap q j b)) := by
    have a : (frame (slot j) (ctrl q b)).columns.length = slot j+2 := by simp [frame,ctrl,Expr.columns,l]
    rw [cap,head,Raw.fs,run,Nat.zero_add,a,token,single,head,locate,locate]
    change splice 0 (cap q j b) (focus v) m = _
    rw [splice,if_neg (by simp only [Fork.focus,cap,Expr.columns,List.length_append,List.length_singleton,a,v];omega)]
    have r : (cap q j b).columns = Column.nil :: (cap q j h).columns := by
      rw [e,cap,frame,ctrl,←Expr.append_snoc,←Expr.append_snoc,←Expr.append_snoc,←Expr.append_snoc,Expr.columns_append];rfl
    dsimp only [Fork.focus]
    rw [r];simp only [Nat.sub_zero,List.drop_succ_cons,List.drop_zero,
      show Expr.ofColumns (cap q j h).columns = cap q j h from cols_inj (TBMSY.Band.list_columns _)]
    rw [if_neg (by simp [cap])];simp [Column.entries,retain];rfl
  rw [qr,e,nested_loop h u ep _ _ _ _ pq,nest,wrap,pack,Closure.bunch_succ,show bunch (slot j) (nest q j (one.append h) m) 0 = .nil from rfl,Option.some.injEq]
  have eq (x : Expr) : Expr.ofColumns x.columns = x := cols_inj (TBMSY.Band.list_columns _)
  simp [cap,token,single,head,replace,fixed0,raiseColumn,Expr.columns,bump,eq]

variable {z : BTBMS.Std} {α : Ordinal.{0}}
theorem step (l : b.columns.length+1=slot j) (g : Generated y) (u : Raw.Step x y) :
    Raw.Step (wrap i j b x) (wrap i j b y) := by
  obtain ⟨ne,q,t⟩ := u
  refine ⟨by simp [wrap,pack],?_⟩
  cases y with
  | nil => contradiction
  | snoc y c =>
    cases c with
    | nil =>
      rw [Raw.fs,run] at t
      obtain rfl := Option.some.inj t
      exact ⟨0,start (b:=frame (slot j) (ctrl i b)) (by simp [frame,ctrl,Expr.columns,l]) 0 y⟩
    | snoc c v h => exact ⟨q,child g l t i⟩

theorem lift_path (l : b.columns.length+1=slot j) (g : Generated y) (p : Path x y) :
    Path (wrap i j b x) (wrap i j b y) := by
  induction p with
  | refl => exact .refl
  | tail _ h ih => exact (ih (generated g (.single h))).tail (step l g h)

theorem table (w : GlobalWO) (pi : 1 ≤ i) (s0 : Solid b) (len : b.columns.length+1=slot j) (e : enc z.val = cap i j b) :
    ∃ s : ℕ → BTBMS.Std, (∀ m, enc (s m).val = nest i j b (m+1)) ∧
      (∀ m, rk w (s m) < rk w z) ∧ rk w z = ⨆ m, rk w (s m) := by
  letI := w
  have g := generated_of_std z.property
  rw [e] at g
  have gb := generated g (R4Prefix.columns g (show b.columns <+: (cap i j b).columns from
    (((List.prefix_append ..).trans (List.prefix_append ..)).trans (List.prefix_append ..)).trans (List.prefix_append ..)))
  choose s h using children z
  refine ⟨s,fun m => Option.some.inj ((h m).symm.trans (by rw [e,read i pi gb s0 len])),?_,limit_eq w z e s h⟩
  intro m
  exact (Ordinal.typein_lt_typein BTBMS.Std.lt).mpr ((lt_iff _ _).mp (fs_lt
    (generated_of_std z.property) (by rw [e];simp [cap]) (h m)))

theorem successor_lt (w : GlobalWO) (e : enc z.val = cap i j b) (lt : α < rk w z) :
    Order.succ α < rk w z := by
  apply lt_of_le_of_ne (Order.succ_le_iff.mpr lt)
  intro f
  obtain ⟨x,h,_⟩ := Vertical.predecessor w z f.symm
  rw [e,cap,head] at h
  have a := (Expr.snoc.inj h).2
  cases a

theorem return_path (w : GlobalWO) (pi : 1 ≤ i) (s0 : Solid b) (len : b.columns.length+1=slot j) (e : enc z.val = cap i j b) (a : BTBMS.Std) (lt : rk w a < rk w z) :
    ∃ t : BTBMS.Std, Path (wrap i j b (enc a.val)) (enc t.val) ∧ rk w t < rk w z := by
  letI := w
  obtain ⟨s,h,u,v⟩ := table w pi s0 len e
  rw [v,Ordinal.lt_iSup_iff] at lt
  obtain ⟨m,k⟩ := lt
  refine ⟨s (m+1),?_,u _⟩
  rw [h,nest,←h]
  exact lift_path len (generated_of_std (s m).property)
    (between w (s m) a ((Ordinal.typein_lt_typein BTBMS.Std.lt).mp k))

#print axioms return_path
end R5Pos.Uniform
