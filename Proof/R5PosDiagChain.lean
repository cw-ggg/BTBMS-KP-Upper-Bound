import R5PosDiagBunch
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
namespace R5Pos.Vertical
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep
open scoped Ordinal
open OrdinalBridge.TbmsLower (phi phi_normal phi_pos_eq lower)
variable {x a b y h : Expr} {c : Column} {m n v i j r q : ℕ} {k : Expr} {w : GlobalWO} {θ : Ordinal.{0}}
open Zeta (pile splice_one clip_pile)
open Diag (ctrl)

theorem back (l : a.columns.length+1=r) (q : ℕ) (k : Expr) (m : ℕ) :
    Raw.fs (mark (r+1) (pack q r k m a)) 1 = some ((pack q r k m a).snoc
       (TBMS.Floor.refine .nil r (List.replicate m (image (r+2) k)))) := by
  let c := bunch r k m
  have e : (ctrl q a).columns.length+1 = r+1 := by simp [ctrl,Expr.columns,l]
  have t := splice_one (c:=c) (d:=.nil) (ctrl q a) .nil e c.entries (by
    rw [Column.entries];cases c.entries <;> rw [retain])
  dsimp only at t
  rw [Expr.append_nil,raise,Expr.append_nil,Column.entries,List.nil_append] at t
  have u : Column.ofEntries (c.entries.map (fun t => (t.1,raise (r+1) (Expr.nil.columns.length+1) t.2))) =
      TBMS.Floor.refine .nil r (List.replicate m (image (r+2) k)) := by
    simp only [c,be,List.map_replicate,Expr.columns,List.length_nil,shift _ _ le_rfl]
    clear t
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.replicate_succ',List.replicate_succ',TBMS.Floor.refine,List.foldl_append]
      rw [TBMS.Floor.refine] at ih
      rw [Column.ofEntries,List.foldl_append];rw [Column.ofEntries] at ih;rw [ih];rfl
  rw [u] at t;exact t

theorem advance (l : a.columns.length+1=r) (q : ℕ) (k : Expr) (m : ℕ) :
    Raw.fs ((pack q r k m a).snoc (pile r 2)) 1 = some (pack r (r+2) k m (pack q r k m a)) := by
  let c := (head q .nil).snoc 1 .nil
  let x := single (bunch r k m)
  have t := splice_one (c:=c) (d:=head r .nil) a x l [(1,.nil)] (by
    simp [c,head,Column.entries,retain,TBMS.Native.cmp,expr_comparators,Expr.columns,raise,lexRun])
  rw [show raise r (x.columns.length+1) x=single (bunch (r+2) k m) by
    change raise r 2 (.snoc .nil _) = _
    rw [raise,moved];rfl] at t
  exact t

theorem short (l : b.columns.length=r+1) (t : 2 ≤ m ∨ k ≠ .nil) (gk : Generated k) (p : 0 < m)
    (g : Generated (b.snoc (TBMS.Floor.refine .nil r (List.replicate m (image (r+2) k))))) :
    Path (b.snoc (pile r 2)) (b.snoc (TBMS.Floor.refine .nil r (List.replicate m (image (r+2) k)))) := by
  rcases leading (generated_ok gk) with rfl|⟨w,hw⟩
  ·
    have e (j : ℕ) : TBMS.Floor.refine .nil r (List.replicate j (image (r+2) .nil)) = pile r j := by
      induction j with
      | zero => rfl
      | succ j ih => rw [List.replicate_succ',TBMS.Floor.refine,List.foldl_append,pile,←ih];rfl
    rw [e] at g ⊢
    exact clip_pile (t.resolve_right (by simp)) (by decide) g
  ·
    have e (j : ℕ) : (TBMS.Floor.refine .nil r (List.replicate j (image (r+2) k))).entries =
        List.replicate j (r,image (r+2) k) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [List.replicate_succ',TBMS.Floor.refine,List.foldl_append,List.replicate_succ']
        change ((_ : Column).snoc r _).entries = _
        rw [Column.entries,←ih];rfl
    have f : Path (b.snoc (head r (image (r+2) k))) (b.snoc (TBMS.Floor.refine .nil r (List.replicate m (image (r+2) k)))) := by
      apply Archive.atom g
      apply AtomPrefix.heads (by simp [head])
      rw [e,show m=m-1+1 by omega,List.replicate_succ];exact ⟨_,rfl⟩
    have u : Path (b.snoc (head r (mark (r+2) .nil))) (b.snoc (head r (image (r+2) k))) := by
      apply Archive.atom (generated g f)
      apply AtomPrefix.inside
      apply AtomPrefix.columns
      rw [cols,hw,List.map_cons];exact ⟨_,rfl⟩
    have s : Raw.fs (b.snoc (head r (mark (r+2) .nil))) 1 = some (b.snoc (pile r 2)) := by
      rw [head,mark,head,Raw.fs,run,Nat.zero_add,l,locate,locate];simp [dropLast];rfl
    exact (Relation.ReflTransGen.single (show Raw.Step _ _ from ⟨by simp,1,s⟩)).trans (u.trans f)

theorem descend (l : a.columns.length+1=r) (t : 2 ≤ m ∨ k ≠ .nil) (gk : Generated k) (p : 0 < m)
    (g : Generated (pack q r k (m+1) a)) :
    Path (pack r (r+2) k m (pack q r k m a)) (pack q r k (m+1) a) := by
  have s : Path ((ctrl q a).snoc ((bunch r k m).snoc r .nil)) _ :=
    Archive.atom g (.inside (.columns List.nil_prefix))
  have u := Vertical.peel l t gk p q
  have e := (Relation.ReflTransGen.single (show Raw.Step _ _ from ⟨by simp,2,u⟩)).trans s
  have v : Path (mark (r+1) (pack q r k m a)) (pack q r k (m+1) a) := by
    cases m with
    | zero => omega
    | succ m =>
      have f := Vertical.first (generated g e)
      exact (Archive.atom (y:=mark (r+1) (pack q r k (m+1) a)) (generated (generated g e) f) (.inside (.columns List.nil_prefix))).trans (f.trans e)
  have z := Vertical.back l q k m
  have y := (Relation.ReflTransGen.single (show Raw.Step _ _ from ⟨by simp [mark],1,z⟩)).trans v
  have h := short (by simp [pack,ctrl,Expr.columns,l]) t gk p (generated g y)
  exact (Relation.ReflTransGen.single (show Raw.Step _ _ from ⟨by simp,1,Vertical.advance l q k m⟩)).trans (h.trans y)

#print axioms descend
end R5Pos.Vertical
