import R5PosDiagInduction
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
namespace R5Pos.Vertical
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep
open scoped Ordinal
open OrdinalBridge.TbmsLower (phi phi_normal phi_pos_eq lower)
variable {x a b y h : Expr} {c : Column} {m n v i j r q : ℕ} {k : Expr} {w : GlobalWO} {θ : Ordinal.{0}}
open Zeta (slot)
open Limit (Lift witness family reach lower_bound lift_of_marker)
open Diag (ctrl)

noncomputable def embed (n : ℕ) (x : Expr) := pack 1 3 x 1 (Diag.base n)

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
      exact ⟨0,start (b:=ctrl 1 (Diag.base n)) rfl 0 b⟩
    | snoc c v h => exact ⟨j,child (b:=Diag.base n) (j:=0) g rfl s 1⟩

theorem lift_path (g : Generated b) (p : Path a b) (n : ℕ) : Path (embed n a) (embed n b) := by
  induction p with
  | refl => exact .refl
  | tail _ h ih => exact (ih (generated g (.single h))).tail (read g h n)

theorem big (n : ℕ) : Generated (embed n (limitChild (n+3))) := by
  have e : raise 1 4 (stair 2 (n+2)) = raise 0 4 (stair 2 (n+2)) := by
    have h := raise_pos 4 (point (n+2)).val
    rw [show enc (point (n+2)).val = limitChild (n+3) from enc_seed (n+3),limitChild,stair,Expr.append_snoc,
      Expr.append_nil,raise,raise,raiseColumn,raiseColumn] at h
    exact (Column.snoc.inj (Expr.snoc.inj h).2).2.2
  have g := Diag.big_std n
  rw [e] at g
  rw [embed,pack,bunch,bunch,limitChild,stair,Expr.append_snoc,Expr.append_nil,app,col,raiseColumn]
  exact g

theorem below (w : GlobalWO) (x : BTBMS.Std) (h : rk w x < rk w (point (n+2))) :
    Path (embed n (enc x.val)) (embed n (limitChild (n+3))) := by
  letI := w
  have a := (local_iff_stop _).mp ((global_iff.mp w) (n+3))
  have t := (lt_iff _ _).mpr (show x.val < BTBMS.seed (n+3) from (Ordinal.typein_lt_typein BTBMS.Std.lt).mp h)
  rw [enc_seed] at t
  exact lift_path ⟨n+3,.refl⟩ (reachable a ⟨n+3,.refl⟩ (generated_of_std x.property) t).to_reflTransGen n

theorem predecessor (w : GlobalWO) {α : Ordinal.{0}} (a : BTBMS.Std) (e : rk w a = Order.succ α) :
    ∃ b : BTBMS.Std, enc a.val = (enc b.val).snoc .nil ∧ rk w b = α := by
  letI := w
  have g := generated_of_std a.property
  cases h : enc a.val with
  | nil => exact ((Order.bot_lt_succ α).ne ((empty_rank w a h).symm.trans e)).elim
  | snoc x c =>
    have ne : enc a.val ≠ .nil := by rw [h];simp
    have sm (b : BTBMS.Std) (i : ℕ) (u : Raw.fs (enc a.val) i = some (enc b.val)) : rk w b ≤ α := by
      exact Order.lt_succ_iff.mp (((Ordinal.typein_lt_typein BTBMS.Std.lt).mpr
        (show b.val < a.val from (lt_iff _ _).mp (fs_lt g ne u))).trans_eq e)
    cases c with
    | nil =>
      obtain ⟨b,t⟩ := children a 0
      have z := sm b 0 t
      rw [h,Raw.fs,run] at t
      have f := Option.some.inj t
      exact ⟨b,by rw [f],le_antisymm z (Order.succ_le_succ_iff.mp
        (e.symm.trans_le (succ_le w a b (by rw [h,f]))))⟩
    | snoc c v h0 =>
      choose s t using children a
      have u := limit_eq w a h s t
      exact ((Order.lt_succ α).not_ge (e.symm.trans_le (u.trans_le
        (Ordinal.iSup_le fun n => sm _ n (t n))))).elim

#print axioms big
#print axioms predecessor
end R5Pos.Vertical
