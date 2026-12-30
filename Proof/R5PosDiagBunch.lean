import R5PosDiagMove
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

theorem leading (l : Legal k) : k = .nil ∨ ∃ z, k.columns = Column.nil :: z := by
  induction k using Expr.rec (motive_2:=fun _ => True)
  · exact .inl rfl
  · rename_i b c ih _
    obtain ⟨u,t⟩ := ok_snoc.mp l
    rcases ih u with rfl|⟨z,e⟩
    · cases c with
      | nil => exact .inr ⟨[],rfl⟩
      | snoc c v h => exact False.elim (last_fits t).2.2.2.1
    exact .inr ⟨z++[c],by rw [Expr.columns,e,List.cons_append]⟩
  · trivial
  · intros;trivial

noncomputable def bunch (r : ℕ) (k : Expr) : ℕ → Column
  | 0 => .nil
  | m+1 => (bunch r k m).snoc r (image (r+1) k)

noncomputable def pack (q r : ℕ) (k : Expr) (m : ℕ) (a : Expr) := (ctrl q a).snoc (bunch r k m)

theorem moved (r d : ℕ) (k : Expr) (m : ℕ) : raiseColumn r d (bunch r k m) = bunch (r+d) k m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [bunch,raiseColumn,ih,shift _ _ (by omega),bunch,show r+1+d=r+d+1 by omega];simp [bump]

theorem be (r : ℕ) (k : Expr) (m : ℕ) : (bunch r k m).entries = List.replicate m (r,image (r+1) k) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [bunch,Column.entries,ih,List.replicate_succ']

theorem bp (s : Solid a) (q r : ℕ) (k : Expr) (m : ℕ) : Solid (pack q r k (m+1) a) := by
  obtain ⟨x,e,u⟩ := s
  refine ⟨pack q r k (m+1) x,by rw [pack,pack,ctrl,ctrl,e,Expr.append_snoc,Expr.append_snoc],?_⟩
  intro c t
  rcases List.mem_append.mp t with t|t
  · rcases List.mem_append.mp t with t|t
    · exact u _ t
    obtain rfl := List.mem_singleton.mp t;simp
  obtain rfl := List.mem_singleton.mp t;simp [bunch]

theorem start (l : b.columns.length = r) (n : ℕ) (k : Expr) :
    Raw.fs (b.snoc (bunch r (k.snoc .nil) 1)) n = some (b.snoc (bunch r k (n+1))) := by
  have e (j : ℕ) : TBMS.Floor.refine .nil r (List.replicate j (image (r+1) k)) = bunch r k j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [List.replicate_succ',TBMS.Floor.refine,List.foldl_append,bunch,←ih];rfl
  rw [bunch,bunch,app,col,head,Raw.fs,run,Nat.zero_add,l,locate,locate]
  simp [dropLast,e]

theorem first (g : Generated (a.snoc (bunch r k (m+1)))) :
    Path (a.snoc (bunch r k 1)) (a.snoc (bunch r k (m+1))) := by
  apply Archive.atom g
  apply AtomPrefix.heads
  · simp [bunch]
  rw [be,be,List.replicate_succ];exact ⟨_,rfl⟩

theorem peel (l : a.columns.length+1 = r) (t : 2 ≤ m ∨ k ≠ .nil) (g : Generated k) (p : 0 < m) (q : ℕ) :
    Raw.fs ((ctrl q a).snoc ((bunch r k m).snoc r .nil)) 2 =
    some ((pack q r k m a).snoc (bunch (r+1) k m)) := by
  let d := bunch r k m
  let c := (head q .nil).snoc 1 .nil
  have z : retain r 1 c.entries d.entries = [] := by
    rw [show d=bunch r k m from rfl,be]
    cases m with
    | zero => omega
    | succ m =>
      rw [List.replicate_succ]
      rcases leading (generated_ok g) with rfl|⟨w,hw⟩
      ·
        cases m with
        | zero => exact (t.resolve_left (by decide) rfl).elim
        | succ m => rw [List.replicate_succ];simp [c,head,Column.entries,retain,TBMS.Native.cmp,expr_comparators,image,TBMSY.Band.list_columns,Expr.columns,raise,lexRun]
      ·
        simp [c,head,Column.entries,retain,TBMS.Native.cmp,expr_comparators,cols,hw,Expr.columns,raise,lexRun]
  change Raw.fs ((a.snoc c).snoc (d.snoc r .nil)) 2 = some (((a.snoc c).snoc d).snoc _)
  rw [Raw.fs,run,locate,Nat.zero_add,show (a.snoc c).columns.length = r by simp [Expr.columns,l]]
  change splice 0 _ ⟨r,r+1,d,0,false⟩ 2 = _
  rw [splice,if_neg (by simp only [Expr.columns,List.length_append,List.length_singleton];omega)]
  dsimp only
  rw [Expr.columns,Expr.columns,List.append_assoc,Nat.sub_zero,show r-1=a.columns.length by omega,
    List.getElem?_append_right le_rfl,List.drop_append,List.drop_eq_nil_of_le (by omega),
    show r-a.columns.length=1 by omega,List.nil_append,show r+1-r=1 by omega]
  have g (j : ℕ) : Column.ofEntries (d.entries.map (raised r j)) = bunch (r+j) k m := by
    rw [←raised_entries,show raiseColumn r j d = _ from moved r j k m]
    exact column_eq (entries_of_list _)
  simp [z,show Expr.ofColumns [d.snoc r .nil] = single (d.snoc r .nil) from rfl,loop,prepend,replace,single,show r+1-r=1 by omega,g,fixed0,TBMSY.Band.list_columns,Expr.columns]
  apply cols_inj;rw [TBMSY.Band.list_columns];simp [Expr.columns,raise,d]

#print axioms peel
end R5Pos.Vertical
