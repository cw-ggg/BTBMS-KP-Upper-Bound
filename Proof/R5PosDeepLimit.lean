import R5PosDeepNext
import OrdinalBridge.CellRanks
/-! 一个控制式覆盖任意多个连续双头扩展。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
namespace R5Pos.Deep
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope
variable {x a b y h : Expr} {c d : Column} {i r n k s t j : ℕ} {A T : Stack} {f : Focus}
open R4Validity R5AdmissibleDomain Tower
open scoped Ordinal
open OneY.PairPTO
open OmegaY.PTO.Gap.Original (nextLimit)

def handlePair (n : ℕ) := mark 3 (pair (limitChild (n+2)))

theorem handlePair_std (n : ℕ) : Generated (handlePair n) := by
  let h := stair 2 (n+1)
  let a := one.snoc (head 1 h)
  have u := hit (seed_control (n+1)) (block_double h)
  have v : Generated (mark 2 a) := generated u (Archive.atom u (.inside (.columns List.nil_prefix)))
  have t := hit v (block_return h)
  have eq : raise 2 1 h = single (head 3 (raise 2 1 (stair 3 n))) := by rw [show h=stair _ _ by rfl,stair];rfl
  rw [eq] at t
  have q : Generated (a.snoc (head 1 (mark 3 .nil))) :=
    generated t (Archive.atom t (.inside (.inside (.columns List.nil_prefix))))
  let r := (head 1 .nil).snoc 1 .nil
  have b : Raw.fs (a.snoc (head 1 (mark 3 .nil))) 2 = some (a.snoc (r.snoc 1 .nil)) := rfl
  have e : Raw.fs (a.snoc (r.snoc 1 .nil)) 1 = some ((pair a).snoc (head 3 (raise 1 2 h))) := by
    simp [Raw.fs,a,head,pair,r,run,one,locate,splice,Expr.columns,retain,Column.entries,loop,prepend,
      replace,fixed0,raise,raiseColumn,Expr.ofColumns,bump,Column.ofEntries,raised]
  have g := hit (hit q b) e
  exact generated g (Archive.atom g (.inside (.columns List.nil_prefix)))

noncomputable def row (n : ℕ) : ℕ → Expr
  | 0 => limitChild (n+2)
  | m+1 => pair (row n m)

theorem len_row (n m : ℕ) : (row n m).columns.length = m+2 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [row,pair,Expr.columns,ih]

theorem solid_row (n m : ℕ) : Solid (row n m) := by
  induction m with
  | zero => refine ⟨stair 1 (n+2),rfl,?_⟩;simp [Full,stair,Expr.columns]
  | succ m ih =>
    obtain ⟨h,e,p⟩ := ih
    refine ⟨pair h,by rw [row,e,pair,pair,Expr.append_snoc],?_⟩
    intro c l;rcases List.mem_append.mp l with l|l
    · exact p c l
    obtain rfl := List.mem_singleton.mp l;simp

theorem handlePair_read (n m : ℕ) : Raw.fs (handlePair n) m = some (row n (m+1)) := by
  let f : Focus := ⟨3,4,.nil,0,false⟩
  let a := single (head 3 .nil)
  let r := (head 1 .nil).snoc 1 .nil
  have q (j k : ℕ) : loop f a [(1,.nil),(1,.nil)] j k = List.replicate k r := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih =>
      rw [loop,prepend,if_neg (by simp [a,single])]
      simp [f,a,r,head,single,raise,replace,TBMSY.Band.list_columns,
        Expr.columns,Column.entries,Column.ofEntries,List.replicate_succ] at ih ⊢
      exact ih _
  have y : Raw.fs (handlePair n) m = some (replace 0 0 (loop f a [(1,.nil),(1,.nil)] 0 m) 0 (handlePair n)) := by
    simp [handlePair,pair,limitChild,stair,Raw.fs,mark,one,head,run,locate,splice,Expr.columns,retain,
      Column.entries,Expr.ofColumns]
    rfl
  have u : (row n (m+1)).columns = (pair (limitChild (n+2))).columns ++ List.replicate m r := by
    clear y
    induction m with
    | zero => simp [row]
    | succ m ih => rw [row,pair,Expr.columns,ih,List.append_assoc,List.replicate_succ']
  rw [y,q,Option.some.injEq]
  apply cols_inj
  rw [handlePair,mark,replace,fixed0,TBMSY.Band.list_columns,u]

theorem handlePair_bound (w : GlobalWO) (n : ℕ) (a : Ordinal.{0}) (l : a < rk w (point (n+1))) :
    ∃ z : BTBMS.Std, enc z.val = handlePair n ∧ nextLimit a ≤ rk w z := by
  letI := w
  have g := handlePair_std n
  obtain ⟨z,h,t⟩ := (generated_iff _).mp g
  refine ⟨⟨z,h⟩,t,?_⟩
  have std (m : ℕ) : ∃ y : BTBMS.Std, enc y.val = row n m := by
    cases m with
    | zero => exact ⟨point (n+1),enc_seed (n+2)⟩
    | succ m =>
      obtain ⟨y,u,e⟩ := (generated_iff _).mp (hit g (handlePair_read n m))
      exact ⟨⟨y,u⟩,e⟩
  choose s u using std
  have le (m : ℕ) : rk w (s m) ≤ rk w (s (m+1)) := by
    apply path_le
    apply R4Prefix.columns (generated_of_std (s _).property)
    rw [u,u,row,pair,Expr.columns];exact List.prefix_append ..
  have top (m : ℕ) : rk w (s m) ≤ rk w ⟨z,h⟩ := by
    apply (le m).trans;apply path_le
    change Path _ (enc z)
    rw [t,u];exact .single ⟨by simp [handlePair,mark],m,handlePair_read n m⟩
  have zero : a < rk w (s 0) := by
    rw [show s 0 = point (n+1) from Subtype.ext (enc_injective ((u 0).trans (enc_seed (n+2)).symm))];exact l
  have p (m : ℕ) : 0 < rk w (s m) := by
    induction m with
    | zero => exact bot_le.trans_lt zero
    | succ m ih => exact ih.trans_le (le _)
  have bound (m : ℕ) : epsilonAbove^[m] a ≤ rk w (s (m*2)) := by
    induction m with
    | zero => exact zero.le
    | succ m ih =>
      have gy := hit g (handlePair_read n (m*2))
      rw [row,← u] at gy
      obtain ⟨j,f,r⟩ := pair_bound (k:=m) w (s (m*2)) (by rw [u];exact solid_row _ _) (p _)
        (by rw [u,len_row];omega) gy
      have eq : j = s (m*2+1) := Subtype.ext (enc_injective (by rw [f,u,u,row]))
      rw [eq] at r
      rw [Function.iterate_succ_apply',Nat.succ_mul]
      exact (epsilonAbove_le (ih.trans_lt (epsilonAbove_lt _)) (epsilonAbove_fixed _)).trans
        (r.trans (le _))
  exact Ordinal.iSup_le fun m => (bound m).trans (top _)

theorem next_limit (w : GlobalWO) {a : Ordinal.{0}} (ha : a < B w) : nextLimit a < B w := by
  letI := w
  obtain ⟨n,l⟩ := large w ha
  obtain ⟨z,_,h⟩ := handlePair_bound w n a l
  exact h.trans_lt (Ordinal.typein_lt_type _ z)

#print axioms next_limit
end R5Pos.Deep
