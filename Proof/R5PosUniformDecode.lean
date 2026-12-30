import R5PosUniformWindow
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
/- 沿首列的首头跟踪连续指向宿主的次数。 -/
mutual
  noncomputable def depth (k : ℕ) (x : Expr) : ℕ :=
    match x with
    | .nil => 0
    | .snoc a c => if a = .nil then count k c else depth k a
  noncomputable def count (k : ℕ) (c : Column) : ℕ :=
    match c with
    | .nil => 0
    | .snoc b v h => if b = .nil then (if v = k then depth (k+1) h + 1 else 0) else count k b
end

theorem depth_head (k : ℕ) (x : Expr) : depth k x = count k (x.columns.head?.getD .nil) := by
  cases x with
  | nil => rfl
  | snoc x c =>
    rw [depth,Expr.columns]
    by_cases e : x = .nil
    · subst x;simp [Expr.columns]
    rw [if_neg e,depth_head k x]
    cases t : x.columns with
    | nil => cases x <;> simp_all [Expr.columns]
    | cons => rfl
termination_by structural x

theorem count_head (k : ℕ) (c : Column) : count k c = match c.entries with
    | [] => 0
    | (v,h)::_ => if v=k then depth (k+1) h + 1 else 0 := by
  cases c with
  | nil => rfl
  | snoc c v h =>
    rw [count,Column.entries]
    by_cases e : c = .nil
    · subst c;simp [Column.entries]
    rw [if_neg e,count_head k c]
    cases t : c.entries with
    | nil => cases c <;> simp_all [Column.entries]
    | cons => rfl
termination_by structural c

theorem run_empty {A : Type} (s : List (A → Ordering)) : lexRun s [] ≠ .lt := by cases s <;> simp [lexRun]

theorem run_one {A : Type} (f : A → Ordering) (s : List (A → Ordering)) (a : A) :
    lexRun (f::s) [a] = .lt ↔ f a = .lt := by
  rw [lexRun];cases f a <;> simp [run_empty]

theorem stair_lt (k i j : ℕ) (x : Expr) (h : ExprLt x (stair k i)) (u : depth k x < j) :
    ExprLt x (stair k j) := by
  induction i generalizing k j x with
  | zero => exact (run_empty _ h).elim
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [depth_head,count_head] at u
      simp only [ExprLt,TBMS.Native.cmp,expr_comparators,stair,Expr.columns,List.nil_append] at h ⊢
      cases t : x.columns with
      | nil => rfl
      | cons c cs =>
        rw [t,List.map_cons,run_one,columnCmp,column_comparators] at h
        rw [List.map_cons,run_one,columnCmp,column_comparators]
        simp only [t,List.head?_cons,Option.getD_some] at u
        cases r : c.entries with
        | nil => rfl
        | cons a as =>
          obtain ⟨v,y⟩ := a
          rw [r,List.map_cons,Column.entries,Column.entries,List.nil_append,run_one,entryCmp] at h
          rw [List.map_cons,Column.entries,Column.entries,List.nil_append,run_one,entryCmp]
          rw [r] at u
          rcases Nat.lt_trichotomy v k with l|rfl|l
          · rw [Nat.compare_eq_lt.mpr l]
          · simp only [ite_true,Nat.succ_lt_succ_iff] at u
            simp only [Nat.compare_eq_eq.mpr (rfl : v=v)] at h ⊢
            exact ih _ _ _ h u
          rw [Nat.compare_eq_gt.mpr l] at h;contradiction

theorem stair_depth (k j : ℕ) (x : Expr) (h : ExprLt x (stair k j)) : depth k x < j := by
  induction j generalizing k x with
  | zero => exact (run_empty _ h).elim
  | succ j ih =>
    rw [depth_head,count_head]
    simp only [ExprLt,TBMS.Native.cmp,expr_comparators,stair,Expr.columns,List.nil_append] at h
    cases t : x.columns with
    | nil => exact Nat.zero_lt_succ _
    | cons c cs =>
      rw [t,List.map_cons,run_one,columnCmp,column_comparators] at h
      simp only [List.head?_cons,Option.getD_some]
      cases r : c.entries with
      | nil => exact Nat.zero_lt_succ _
      | cons a as =>
        obtain ⟨v,y⟩ := a
        by_cases e : v=k
        · subst k
          rw [r,List.map_cons,Column.entries,Column.entries,List.nil_append,run_one,entryCmp,Nat.compare_eq_eq.mpr rfl] at h
          simpa using ih (v+1) y h
        simp [e]

def tail (x : Expr) := Expr.ofColumns x.columns.tail
def index (x : Expr) := depth 1 (tail x)

theorem strip (x : BTBMS.Std) (n : ℕ) : x.val < (point n).val ↔ ExprLt (tail (enc x.val)) (stair 1 (n+1)) := by
  rw [←lt_iff,point,enc_seed,limitChild]
  rcases Vertical.leading (generated_ok (generated_of_std x.property)) with h|⟨s,h⟩
  · rw [h];rfl
  simp only [ExprLt,TBMS.Native.cmp,expr_comparators,tail,TBMSY.Band.list_columns,Expr.columns_append,h,
    one,Expr.columns,List.nil_append,List.cons_append,List.map_cons,List.tail_cons]
  rw [lexRun,(columnCmp_eq_iff _ _).mpr rfl]

theorem decode (w : GlobalWO) (x : BTBMS.Std) (n : ℕ) : rk w x < rk w (point n) ↔ index (enc x.val) ≤ n := by
  letI := w
  rw [rk,rk,Ordinal.typein_lt_typein]
  change x.val < (point n).val ↔ _
  rw [strip,index,←Nat.lt_succ_iff]
  refine ⟨stair_depth _ _ _,?_⟩
  intro h
  obtain ⟨m,hm⟩ := cover x.property
  have u : x.val < (point m).val := hm.trans_lt (seed_strict (Nat.lt_succ_self m))
  exact stair_lt _ _ _ _ ((strip x m).mp u) h

theorem depth_stair (k n : ℕ) : depth k (stair k n) = n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => rw [stair,depth,count];simp [ih]

theorem seed_index (n : ℕ) : index (seed n) = n+3 := by
  rw [index,depth_head,tail,TBMSY.Band.list_columns]
  change count 1 (head 1 (stair 2 (n+2))) = _
  simp [head,count,depth_stair]

theorem between_seed (w : GlobalWO) (n : ℕ) : ∃ z : BTBMS.Std, enc z.val = seed n ∧
    rk w (point (n+2)) < rk w z ∧ rk w z < rk w (point (n+3)) ∧ ∀ i, E i (rk w z) = rk w z := by
  obtain ⟨y,g,e⟩ := (generated_iff _).mp (seed_std n)
  let z : BTBMS.Std := ⟨y,g⟩
  have t : enc z.val = seed n := e
  refine ⟨z,t,?_,(decode w z (n+3)).mpr (by rw [t,seed_index]),uniform_seed w _ t⟩
  apply strict_prefix
  · rw [t,show enc (point (n+2)).val = Diag.base n from enc_seed (n+3)]
    exact (cap_prefix 1 0 (Diag.base n)).trans (List.prefix_append ..)
  rw [t,show enc (point (n+2)).val = Diag.base n from enc_seed (n+3)]
  intro h
  have u : 2 = 7 := congrArg (fun x : Expr => x.columns.length) h
  omega

#print axioms decode
#print axioms between_seed
end R5Pos.Uniform
