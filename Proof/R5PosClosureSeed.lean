import R5PosClosureInduction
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

def embed (n : ℕ) (x : Expr) := pack 1 3 x 1 (Diag.base n)

theorem big (n : ℕ) : Generated (embed n (limitChild (n+3))) := by
  let v := frame 3 (ctrl 1 (Diag.base n))
  let y := v.snoc (head 3 (token 6))
  have s : Raw.fs (mark 4 (handle n)) 2 = some y := by
    simp [y,v,frame,ctrl,Diag.base,Raw.fs,handle,Iter.base,token,single,head,pair,mark,run,one,locate,splice,
      Expr.columns,retain,Column.entries,loop,prepend,replace,fixed0,raise,raiseColumn,Expr.ofColumns,bump,Column.ofEntries]
  have e : raise 1 6 (stair 2 (n+2)) = raise 0 6 (stair 2 (n+2)) := by
    have t := raise_pos 6 (point (n+2)).val
    rw [show enc (point (n+2)).val = limitChild (n+3) from enc_seed (n+3),limitChild,stair,Expr.append_snoc,
      Expr.append_nil,raise,raise,raiseColumn,raiseColumn] at t
    exact (Column.snoc.inj (Expr.snoc.inj t).2).2.2
  have t : ∃ z, Raw.fs y 1 = some (v.snoc (head 3 z)) ∧
      (image 6 (limitChild (n+3))).columns <+: z.columns := by
    simp [y,v,frame,ctrl,Diag.base,Raw.fs,token,single,head,run,one,locate,splice,
      Expr.columns,retain,Column.entries,loop,prepend,replace,fixed0,raise,raiseColumn,Expr.ofColumns,bump,Column.ofEntries,
      Raw.above,raised,limitChild,stair,Expr.append_snoc,app,Vertical.col]
    simp [stair,raise,raiseColumn,bump] at e
    rw [e];exact ⟨[_,_,_,_],rfl⟩
  obtain ⟨z,u,p⟩ := t
  have g := hit (hit (Fork.token_mark n) s) u
  exact generated g (Archive.atom g (.inside (.columns p)))

theorem read (g : Generated b) (u : Raw.Step a b) (n : ℕ) : Raw.Step (embed n a) (embed n b) := by
  obtain ⟨ne,j,s⟩ := u
  refine ⟨by simp [embed,pack],?_⟩
  cases b with
  | nil => contradiction
  | snoc b c =>
    cases c with
    | nil =>
      rw [Raw.fs,run] at s
      obtain rfl := Option.some.inj s
      exact ⟨0,start (b:=frame 3 (ctrl 1 (Diag.base n))) rfl 0 b⟩
    | snoc c v h => exact ⟨j,child (b:=Diag.base n) (j:=0) g rfl s 1⟩

theorem lift_path (g : Generated b) (p : Path a b) (n : ℕ) : Path (embed n a) (embed n b) := by
  induction p with
  | refl => exact .refl
  | tail _ h ih => exact (ih (generated g (.single h))).tail (read g h n)

theorem below (w : GlobalWO) (x : BTBMS.Std) (h : rk w x < rk w (point (n+2))) :
    Path (embed n (enc x.val)) (embed n (limitChild (n+3))) := by
  letI := w
  have a := (local_iff_stop _).mp ((global_iff.mp w) (n+3))
  have t := (lt_iff _ _).mpr (show x.val < BTBMS.seed (n+3) from (Ordinal.typein_lt_typein BTBMS.Std.lt).mp h)
  rw [enc_seed] at t
  exact lift_path ⟨n+3,.refl⟩ (reachable a ⟨n+3,.refl⟩ (generated_of_std x.property) t).to_reflTransGen n

theorem supply_under (w : GlobalWO) (x : BTBMS.Std) (e : rk w x = Order.succ α)
    (y : BTBMS.Std) (p : Path (embed n (enc x.val)) (enc y.val)) :
    ∃ (z : BTBMS.Std) (v : Expr), Lift (H (0+ω^α)).fn w 3 v ∧ Solid v ∧ v.columns.length+1=slot 6 ∧
      (enc (point (n+2)).val).columns <+: v.columns ∧ enc z.val = Enum.cap 3 6 v ∧ rk w z ≤ rk w y := by
  obtain ⟨a,t,u⟩ := Vertical.predecessor w x e
  have gy := generated_of_std y.property
  rw [t] at p
  have q : Path (pack 1 3 (enc a.val) 4 (Diag.base n)) (enc y.val) :=
    (Relation.ReflTransGen.single (show Raw.Step _ (embed n ((enc a.val).snoc .nil)) from
      ⟨by simp [embed,pack],3,start (b:=frame 3 (ctrl 1 (Diag.base n))) rfl 3 _⟩)).trans p
  have d := advance_path (r:=3) rfl (by decide) (generated_of_std a.property) (by decide) (generated gy q)
  let b := pad 1 3 (enc a.val) 3 (Diag.base n)
  let v := pad 3 9 (enc a.val) 2 b
  have d' := advance_path (a:=b) (r:=9) rfl (by decide) (generated_of_std a.property) (by decide) (generated gy (d.trans q))
  have g := generated gy ((d'.trans d).trans q)
  have r : Path (Enum.cap 3 6 v) (enc y.val) := (R4Prefix.columns g
    ((List.prefix_append ..).trans (List.prefix_append ..))).trans ((d'.trans d).trans q)
  have h := generated gy r
  obtain ⟨z,z0,z1⟩ := (generated_iff _).mp h
  have sb : Solid b := pad_solid (solid_row (n+1) 0) _ _ _ _
  refine ⟨⟨z,z0⟩,v,?_,pad_solid sb _ _ _ _,rfl,?_,z1,path_le w _ _ (by change Path (enc z) _;rw [z1];exact r)⟩
  · have init : Lift (H 0).fn w 0 b := by
      rw [zero]
      exact Enum.extend (f:=Enum.gammaBase.fn) (i:=0) (w:=w) (a:=handle n)
        (fun t => Fork.enumerate w n t) (by exact ⟨[_,_,_,_],rfl⟩)
    rw [←u]
    exact fun {_ _} t => Enum.extend (b:=v) (gain (cover_all w a) init sb (j:=3) rfl (by decide) 1)
      ((List.prefix_append ..).trans (List.prefix_append ..)) t
  rw [show enc (point (n+2)).val = Diag.base n from enc_seed (n+3)]
  exact (pad_ext ..).trans (pad_ext ..)

theorem supply_first (w : GlobalWO) (x : BTBMS.Std) (e : rk w x = Order.succ α)
    (l : rk w x < rk w (point (n+2))) :
    ∃ (z : BTBMS.Std) (v : Expr), Lift (H (0+ω^α)).fn w 3 v ∧ Solid v ∧ v.columns.length+1=slot 6 ∧
      (enc (point (n+2)).val).columns <+: v.columns ∧ enc z.val = Enum.cap 3 6 v := by
  obtain ⟨y,g,t⟩ := (generated_iff _).mp (big n)
  obtain ⟨z,v,u,s,d,q,r,_⟩ := supply_under (n:=n) w x e ⟨y,g⟩ (by change Path _ (enc y);rw [t];exact below w x l)
  exact ⟨z,v,u,s,d,q,r⟩

#print axioms big
#print axioms supply_first
end R5Pos.Closure
