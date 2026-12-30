import R5PosClosurePeel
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

theorem back (l : a.columns.length+1=r) (q : ℕ) (k : Expr) (m : ℕ) (g : Generated (mark (r+3) (pad q r k m a))) :
    Path ((pad q r k m a).snoc
       (TBMS.Floor.refine .nil r (List.replicate m (image (r+6) k)))) (mark (r+3) (pad q r k m a)) := by
  let c := bunch r k m
  have e : (frame r (ctrl q a)).columns.length+1 = r+3 := by simp [frame,ctrl,Expr.columns,l]
  have t := splice_one (c:=c) (d:=.nil) (frame r (ctrl q a)) (frame (r+3) .nil) e c.entries (by
    rw [Column.entries];cases c.entries <;> rw [retain])
  dsimp only at t
  rw [Column.entries,List.nil_append] at t
  have u : Column.ofEntries (c.entries.map (fun t => (t.1,raise (r+3) (3) t.2))) =
      TBMS.Floor.refine .nil r (List.replicate m (image (r+6) k)) := by
    simp only [c,be,List.map_replicate,shift _ _ le_rfl]
    clear t g
    induction m using Nat.rec with
    | zero => rfl
    | succ m ih =>
      rw [List.replicate_succ',List.replicate_succ',TBMS.Floor.refine,List.foldl_append]
      rw [TBMS.Floor.refine] at ih
      rw [Column.ofEntries,List.foldl_append];rw [Column.ofEntries] at ih;rw [ih];rfl
  rw [show (frame (r+3) .nil).columns.length+1=3 from rfl,u] at t
  simp only [frame,Expr.append_snoc,Expr.append_nil] at t
  exact (R4Prefix.columns (hit g t) ((List.prefix_append ..).trans (List.prefix_append ..))).tail ⟨by simp [mark],1,t⟩

theorem short (l : b.columns.length=r+5) (t : 2 ≤ m ∨ k ≠ .nil) (gk : Generated k) (p : 0 < m)
    (g : Generated (b.snoc (TBMS.Floor.refine .nil r (List.replicate m (image (r+6) k))))) :
    Path (b.snoc (pile r 2)) (b.snoc (TBMS.Floor.refine .nil r (List.replicate m (image (r+6) k)))) := by
  rcases Vertical.leading (generated_ok gk) with rfl|⟨w,hw⟩
  ·
    have e (j : ℕ) : TBMS.Floor.refine .nil r (List.replicate j (image (r+6) .nil)) = pile r j := by
      induction j using Nat.rec with
      | zero => rfl
      | succ j ih => rw [List.replicate_succ',TBMS.Floor.refine,List.foldl_append,pile,←ih];rfl
    rw [e] at g ⊢
    exact clip_pile (t.resolve_right (by simp)) (by decide) g
  ·
    have e (j : ℕ) : (TBMS.Floor.refine .nil r (List.replicate j (image (r+6) k))).entries =
        List.replicate j (r,image (r+6) k) := by
      induction j using Nat.rec with
      | zero => rfl
      | succ j ih =>
        rw [List.replicate_succ',TBMS.Floor.refine,List.foldl_append,List.replicate_succ']
        change ((_ : Column).snoc r _).entries = _
        rw [Column.entries,←ih];rfl
    have f : Path (b.snoc (head r (image (r+6) k))) (b.snoc (TBMS.Floor.refine .nil r (List.replicate m (image (r+6) k)))) := by
      apply Archive.atom g
      apply AtomPrefix.heads (by simp [head])
      rw [e,show m=m-1+1 by omega,List.replicate_succ];exact ⟨_,rfl⟩
    have u : Path (b.snoc (head r (mark (r+6) .nil))) (b.snoc (head r (image (r+6) k))) := by
      apply Archive.atom (generated g f)
      apply AtomPrefix.inside
      apply AtomPrefix.columns
      rw [Vertical.cols,hw,List.map_cons];exact ⟨_,rfl⟩
    have s : Raw.fs (b.snoc (head r (mark (r+6) .nil))) 1 = some (b.snoc (pile r 2)) := by
      rw [head,mark,head,Raw.fs,run,Nat.zero_add,l,locate,locate];simp [dropLast];rfl
    exact (Relation.ReflTransGen.single (show Raw.Step _ _ from ⟨by simp,1,s⟩)).trans (u.trans f)

theorem advance_path (l : a.columns.length+1=r) (pr : 1 < r) (gk : Generated k) (p : 2 ≤ m)
    (g : Generated (pack q r k (m+1) a)) :
    Path (pack r (r+6) k m (pad q r k m a)) (pack q r k (m+1) a) := by
  have s : Path ((frame r (ctrl q a)).snoc ((bunch r k m).snoc r .nil)) _ :=
    Archive.atom g (.inside (.columns List.nil_prefix))
  have u := peel l pr gk p q
  have e := (Relation.ReflTransGen.single (show Raw.Step _ _ from ⟨by simp,2,u⟩)).trans s
  have v : Path (mark (r+3) (pad q r k m a)) (pack q r k (m+1) a) := by
    cases m with
    | zero => omega
    | succ m =>
      have h : Path ((pad q r k (m+1) a).snoc (bunch (r+3) k (m+1))) _ :=
        R4Prefix.columns (generated g e) ((List.prefix_append ..).trans (List.prefix_append ..))
      have f := first (generated (generated g e) h)
      exact (Archive.atom (y:=mark (r+3) (pad q r k (m+1) a)) (generated (generated (generated g e) h) f)
        (.inside (.columns List.nil_prefix))).trans ((f.trans h).trans e)
  have y := (back l q k m (generated g v)).trans v
  have h := short (by simp [pad,frame,pack,ctrl,Expr.columns,l]) (.inl p) gk (by omega) (generated g y)
  obtain ⟨_,eq,pref⟩ := advance l pr q k m
  exact ((R4Prefix.columns (hit (generated g (h.trans y)) eq) pref).tail ⟨by simp,1,eq⟩).trans (h.trans y)

#print axioms advance_path
end R5Pos.Closure
