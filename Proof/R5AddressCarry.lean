import R5AddressTail

/-! 从目标的通过检验的地址得到严格后继的地址，只更改最后一步及其后缀。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Address
open IBLP IBLP.WF030 IBLP.Shift
variable {X Z : Diagram} {i : Ordinal.{0}} {k : ℕ} {u v : List ℕ}

theorem take_first (s : Sound Z) (a : nextAt i Z k) (t : trace i Z v) :
    ∃ w, v = k :: w ∧ trace i (op Z k) w := by
  obtain ⟨w,b,_⟩ := finite (s.next _) a.1
  exact ⟨w,unique t (show trace i Z (k::w) from ⟨a,b⟩),b⟩

theorem above (p : Path D Z) (c : Star.certificate X Z (u++[k]) = true) : R X < R Z := by
  cases u with
  | nil =>
    have e := (Star.shortest p c).1
    simp only [List.nil_append,Star.certificate,Bool.and_eq_true,decide_eq_true_eq] at c
    exact step_lt (sound030.ofPath p) ⟨c.1.1,k,e.symm⟩
  | cons j u =>
    have z := sound030.ofPath p
    rw [List.cons_append] at c
    rw [Star.certificate,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at c
    have d := (z.next j).paths.mp (show Generated op (op Z j) X from
      ⟨_,(Star.shortest (p.next j (z.always j)) c.2).1⟩)
    exact (Star.down (p.next j (z.always j)) d).trans_lt (step_lt z ⟨c.1.1,j,rfl⟩)

theorem share (p : Path D Z) (c : Star.certificate X Z (u++[k]) = true)
    (e : R X = i) (t : trace i Z v) :
    ∃ w, v = u ++ w ∧ trace i (run op Z u) w ∧ Star.certificate X (run op Z u) [k] = true := by
  induction u generalizing Z v with
  | nil => exact ⟨v,rfl,t,c⟩
  | cons j u ih =>
    have s := sound030.ofPath p
    have r := p.next j (s.always _)
    rw [List.cons_append,Star.certificate,Bool.and_eq_true,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,decide_eq_true_eq] at c
    have a : nextAt i Z j := by
      refine ⟨(live (s.next j)).mpr (e.symm.trans_lt (above r c.2)),?_⟩
      intro m l
      obtain ⟨d,f⟩ := c.1
      have q := Star.smaller_test (f.resolve_left (by omega)) (s.ofPath (s.paths.mp
        (show Generated op Z X from ⟨j::(u++[k]),(Star.shortest r c.2).1⟩)))
      have b := Star.down (p.next (j-1) (s.always _)) (Path.ofPrefix (s.nested (by omega : m ≤ j-1)))
      exact (graph _ (s.next _)).mpr ((b.trans q.le).trans_eq e)
    obtain ⟨z,rfl,b⟩ := take_first s a t
    obtain ⟨w,rfl,h,f⟩ := ih r c.2 b
    exact ⟨w,rfl,h,f⟩

/-- 先取刚好超过目标的子项。再删到只多一行，最后只用下标 1。 -/
def suffix (Z : Diagram) (k m : ℕ) : List ℕ :=
  advance Z k :: (List.replicate ((op Z (advance Z k)).length - ((op Z k).length+1)) 0 ++
    List.replicate m 1)

theorem last (p : Path D Z) (c : Star.certificate X Z [k] = true)
    (e : R X = i) (t : trace i Z v) :
    if (active Z).pivot = 0 then k = 0 ∧ v = [] else ∃ m, v = suffix Z k m := by
  have s := sound030.ofPath p
  have a : op Z k = X := (Star.shortest p c).1
  have g := (congrArg R a).trans e
  split
  · next h =>
    have eq (n : ℕ) : op Z n = op Z k := by simp only [op,if_pos (Or.inr h)]
    have z : stop i Z := ⟨h,(graph i (s.next _)).mpr ((congrArg R (eq 0)).trans g).le⟩
    refine ⟨?_,unique t (show trace i Z [] from z)⟩
    rw [Star.certificate,Bool.and_eq_true,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at c
    rcases c.1.2 with h|r
    · exact of_decide_eq_true h
    rw [eq,a,Star.initialTest] at r
    simp at r
  next h =>
    obtain ⟨b,f⟩ := follows s (Nat.pos_of_ne_zero h) k
    have u : nextAt i Z (advance Z k) := ⟨(live (s.next _)).mpr (g.symm.trans_lt b),
      fun j l => (graph i (s.next j)).mpr ((f j l).trans_eq g)⟩
    obtain ⟨w,rfl,d⟩ := take_first s u t
    obtain ⟨l,_,m⟩ := next_width s (Nat.pos_of_ne_zero h) k
    obtain ⟨j,rfl⟩ := tail (s.next _) (s.nested l.le) m g d
    exact ⟨j,rfl⟩

theorem carry (p : Path D Z) (c : Star.certificate X Z (u++[k]) = true)
    (e : R X = i) (t : trace i Z v) :
    let A := run op Z u
    if (active A).pivot = 0 then k = 0 ∧ v = u else ∃ m, v = u ++ suffix A k m := by
  obtain ⟨w,rfl,t',c'⟩ := share p c e t
  have h := last (below_run p u) c' e t'
  dsimp only
  split
  · next z => rw [if_pos z] at h;rw [h.2,List.append_nil];exact ⟨h.1,rfl⟩
  next z =>
    rw [if_neg z] at h
    obtain ⟨m,rfl⟩ := h;exact ⟨m,rfl⟩

end R5Address
