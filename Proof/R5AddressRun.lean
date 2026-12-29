import R5AddressBound

/-! 由等秩图的地址算出严格后继的最短地址。程序只计算原版有限图。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Address
open IBLP IBLP.WF030 IBLP.Shift
variable {X Z : Diagram} {i : Ordinal.{0}} {n m k : ℕ} {u v : List ℕ}

/-- 每层至多运行两次上一层，遇到零枢轴立即返回。 -/
def batch : ℕ → Diagram → Diagram × ℕ :=
  Nat.rec (motive := fun _ => Diagram → Diagram × ℕ)
    (fun Z => if (active Z).pivot = 0 then (Z,0) else (op Z 1,1))
    (fun _ f Z =>
      let a := f Z
      if (active a.1).pivot = 0 then a else
        let b := f a.1
        (b.1,a.2+b.2))

theorem walk_add (Z : Diagram) (a b : ℕ) : walk (walk Z a) b = walk Z (a+b) := by
  simp only [walk,run,List.replicate_add,List.foldl_append]

theorem done_pivot (t : trace i Z (List.replicate m 1)) : (active (walk Z m)).pivot = 0 := by
  have h := split_ones t le_rfl
  rw [Nat.sub_self] at h
  exact (show stop i (walk Z m) from h).1

theorem batch_spec (t : trace i Z (List.replicate m 1)) (n : ℕ) :
    batch n Z = (walk Z (min m (2^n)),min m (2^n)) := by
  induction n generalizing Z m with
  | zero =>
    change (if (active Z).pivot = 0 then (Z,0) else (op Z 1,1)) = _
    cases m with
    | zero => rw [if_pos (show (active Z).pivot=0 from done_pivot t)];rfl
    | succ m =>
      have a : 0 < (active Z).pivot := pivot t (Nat.succ_pos _)
      rw [if_neg a.ne',pow_zero,min_eq_right (by omega : 1 ≤ m+1)];rfl
  | succ n ih =>
    have eq : batch (n+1) Z =
        if (active (batch n Z).1).pivot = 0 then batch n Z else
          ((batch n (batch n Z).1).1,(batch n Z).2 + (batch n (batch n Z).1).2) := rfl
    rw [eq,ih t,pow_succ,Nat.mul_two]
    rcases le_or_gt m (2^n) with l|l
    · rw [min_eq_left l,if_pos (done_pivot t),min_eq_left (by omega)]
    rw [min_eq_right l.le,if_neg (pivot t l).ne',ih (split_ones t l.le)]
    simp only [walk_add,show 2^n+min (m-2^n) (2^n) = min m (2^n+2^n) by omega]

def onesCount (Z : Diagram) : ℕ := (batch ((Z.length+1)*2) Z).2

theorem runs (p : Path D Z) (t : trace i Z (List.replicate m 1)) : onesCount Z = m := by
  by_cases h : m = 0
  · rw [onesCount,batch_spec t,h,min_eq_left (Nat.zero_le _)]
  have a : Z ≠ [] := by
    rintro rfl
    exact (show 0 < (0 : ℕ) from pivot t (by omega : 0 < m)).false
  have b : m ≤ 2^((Z.length+1)*2) := by
    rw [Nat.mul_two,pow_add]
    exact (count p a t).le.trans (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self).le)
  rw [onesCount,batch_spec t,min_eq_left b]

def finishAt (Z : Diagram) (k : ℕ) : List ℕ :=
  let W := op Z (advance Z k)
  let a := W.length - ((op Z k).length + 1)
  suffix Z k (onesCount (run op W (List.replicate a 0)))

/-- 输入以 Z 为起点、已通过最短路检验的非空地址。 -/
def upgrade (Z : Diagram) (w : List ℕ) : List ℕ :=
  let u := w.dropLast
  let A := run op Z u
  if (active A).pivot = 0 then u else u ++ finishAt A (w.getLast?.getD 0)

theorem remain (t : trace i Z (u++v)) : trace i (run op Z u) v := by
  induction u generalizing Z with
  | nil => exact t
  | cons k u ih => rw [List.cons_append] at t;exact ih t.2

theorem computes (p : Path D Z) (c : Star.certificate X Z (u++[k]) = true)
    (e : R X = i) (t : trace i Z v) : upgrade Z (u++[k]) = v := by
  have h := carry p c e t
  dsimp only at h
  simp only [upgrade,List.dropLast_concat,List.getLast?_append,List.getLast?_singleton,
    Option.some_or,Option.getD_some]
  split
  · next z => rw [if_pos z] at h;exact h.2.symm
  next z =>
    rw [if_neg z] at h
    obtain ⟨m,rfl⟩ := h
    let A := run op Z u
    let W := op A (advance A k)
    let a := W.length - ((op A k).length + 1)
    have q := below_run p u
    have f := q.next (advance A k) ((sound030.ofPath q).always _)
    have b : trace i W (List.replicate a 0 ++ List.replicate m 1) := (remain t).2
    have r := runs (below_run f (List.replicate a 0)) (remain b)
    change u ++ suffix A k (onesCount (run op W (List.replicate a 0))) = _
    rw [r]

end R5Address
