import R5PosClosureIndex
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

def frame (r : ℕ) (b : Expr) := (b.snoc (head r (token (r+1)))).snoc (head r (token (r+2)))

def bunch (r : ℕ) (k : Expr) (m : ℕ) := Nat.rec (motive:=fun _ => Column) .nil
  (fun _ c => c.snoc r (image (r+3) k)) m

def pack (q r : ℕ) (k : Expr) (m : ℕ) (a : Expr) := (frame r (ctrl q a)).snoc (bunch r k m)

def pad (q r : ℕ) (k : Expr) (m : ℕ) (a : Expr) := frame (r+3) (pack q r k m a)

theorem bunch_succ (r m : ℕ) (k : Expr) : bunch r k (m+1) = (bunch r k m).snoc r (image (r+3) k) := rfl

theorem be (r : ℕ) (k : Expr) (m : ℕ) : (bunch r k m).entries = List.replicate m (r,image (r+3) k) := by
  induction m using Nat.rec with
  | zero => rfl
  | succ m ih => rw [bunch_succ,Column.entries,ih,List.replicate_succ']

theorem moved (r d : ℕ) (k : Expr) (m : ℕ) : raiseColumn r d (bunch r k m) = bunch (r+d) k m := by
  induction m using Nat.rec with
  | zero => rfl
  | succ m ih => rw [bunch_succ,raiseColumn,ih,shift _ _ (by omega),bunch_succ,show r+3+d=r+d+3 by omega];simp [bump]

theorem shift_frame (b : Expr) (d : ℕ) (l : 1 < r) (u : r ≤ v) :
    raise r d (frame v b) = frame (v+d) (raise r d b) := by
  simp [frame,raise,raiseColumn,bump,head,token,single,l,show ¬v < r by omega,show ¬v+1 < r by omega,
    show ¬v+2 < r by omega,show v+1+d = v+d+1 by omega,show v+2+d = v+d+2 by omega]

theorem snoc_solid (s : Solid a) (ne : c ≠ .nil) : Solid (a.snoc c) := by
  obtain ⟨x,e,t⟩ := s
  refine ⟨x.snoc c,by rw [e,Expr.append_snoc],?_⟩
  intro d u
  rcases List.mem_append.mp u with p|p
  · exact t _ p
  obtain rfl := List.mem_singleton.mp p;exact ne

theorem frame_solid (r : ℕ) (s : Solid a) : Solid (frame r a) :=
  snoc_solid (snoc_solid s (by simp [head])) (by simp [head])

theorem pad_solid (s : Solid a) (q r : ℕ) (k : Expr) (m : ℕ) : Solid (pad q r k (m+1) a) :=
  frame_solid _ (snoc_solid (frame_solid _ (snoc_solid s (by simp))) (by simp [bunch_succ]))

theorem pad_ext (q r : ℕ) (k : Expr) (m : ℕ) (a : Expr) : a.columns <+: (pad q r k m a).columns := by
  simp only [pad,pack,frame,ctrl,Expr.columns,List.append_assoc];exact List.prefix_append ..

theorem pad_len (q m : ℕ) (k : Expr) (l : a.columns.length+1=slot j) :
    (pad q (slot j) k m a).columns.length+1 = slot (j+3) := by
  simp only [pad,pack,frame,ctrl,Expr.columns,List.length_append,List.length_singleton,l,slot];omega

theorem first (g : Generated (a.snoc (bunch r k (m+1)))) :
    Path (a.snoc (bunch r k 1)) (a.snoc (bunch r k (m+1))) := by
  apply Archive.atom g
  apply AtomPrefix.heads
  · simp [bunch_succ]
  rw [be,be,List.replicate_succ];exact ⟨_,rfl⟩

theorem start (l : b.columns.length = r+2) (n : ℕ) (k : Expr) :
    Raw.fs (b.snoc (bunch r (k.snoc .nil) 1)) n = some (b.snoc (bunch r k (n+1))) := by
  have e (j : ℕ) : TBMS.Floor.refine .nil r (List.replicate j (image (r+3) k)) = bunch r k j := by
    induction j using Nat.rec with
    | zero => rfl
    | succ j ih => rw [List.replicate_succ',TBMS.Floor.refine,List.foldl_append,bunch_succ,←ih];rfl
  change Raw.fs (b.snoc (head r (image (r+3) (k.snoc .nil)))) _ = _
  rw [app,Vertical.col,head,head,Raw.fs,run,Nat.zero_add,l,locate,locate]
  simp [dropLast,e]

theorem child (g : Generated (x.snoc (c.snoc v h))) (l : b.columns.length+1 = slot j)
    (u : Raw.fs (x.snoc (c.snoc v h)) n = some y) (q : ℕ) :
    Raw.fs (pack q (slot j) (x.snoc (c.snoc v h)) 1 b) n = some (pack q (slot j) y 1 b) := by
  have t := Vertical.outside g u (j+2) (b:=frame (slot j) (ctrl q b))
    (by simp only [frame,ctrl,Expr.columns,List.length_append,List.length_singleton,l,slot];omega) (slot j)
  rw [show (j+2)*2+2=slot j+3 by unfold slot;omega] at t
  exact t

#print axioms start
#print axioms child
end R5Pos.Closure
