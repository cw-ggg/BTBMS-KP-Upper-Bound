import R5TriDepthTable

/-! 只查一行。取首个尚未删去的真子项，在末枢轴为零且前缀已删时停止。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace R5TriDepth
open IBLP IBLP.WF030 IBLP.Shift
variable {i : ℕ} {X : Diagram} {u v : List ℕ}

def stop (i : ℕ) (X : Diagram) := (active X).pivot = 0 ∧ gone i (op X 0)

def nextAt (i : ℕ) (X : Diagram) (n : ℕ) :=
  ¬gone i (op X n) ∧ ∀ j, j < n → gone i (op X j)

def trace (i : ℕ) (X : Diagram) (u : List ℕ) : Prop :=
  List.rec (motive := fun _ => Diagram → Prop) (stop i)
    (fun n _ t Y => nextAt i Y n ∧ t (op Y n)) u X

theorem live (s : Sound X) : ¬gone i X ↔ time i < R X := by rw [graph i s,not_le]

theorem nonempty (s : Sound X) (h : ¬gone i X) : X ≠ [] := by
  intro e
  have l := (live s).mp h
  rw [e,rank_empty] at l
  exact (not_lt_of_ge bot_le) l

theorem move (s : Sound X) (h : ¬gone i X) (k : ¬ stop i X) : ∃ n, nextAt i X n := by
  classical
  have e : ∃ j, ¬gone i (op X j) := by
    rcases Nat.eq_zero_or_pos (active X).pivot with t|t
    · exact ⟨0,fun a => k ⟨t,a⟩⟩
    have a := (live s).mp h
    rw [expand_lim s t,Ordinal.lt_iSup_iff] at a
    obtain ⟨n,l⟩ := a
    exact ⟨n+2,(live (s.next _)).mpr l⟩
  exact ⟨Nat.find e,Nat.find_spec e,fun _ l => not_not.mp (Nat.find_min e l)⟩

theorem exclusive {n : ℕ} (h : stop i X) (e : nextAt i X n) : False := by
  have z : op X n = op X 0 := by simp only [op,if_pos (Or.inr h.1)]
  exact e.1 (z.symm ▸ h.2)

theorem unique (p : trace i X u) (q : trace i X v) : u = v := by
  induction u generalizing X v with
  | nil => cases v with
    | nil => rfl
    | cons => exact (exclusive p q.1).elim
  | cons m u ih => cases v with
    | nil => exact (exclusive q p.1).elim
    | cons n v =>
      have t : m = n := le_antisymm (le_of_not_gt fun l => q.1.1 (p.1.2 _ l))
        (le_of_not_gt fun l => p.1.1 (q.1.2 _ l))
      subst n
      exact congrArg (List.cons m) (ih p.2 q.2)

theorem finite (s : Sound X) (h : ¬gone i X) : ∃! u, trace i X u := by
  induction s with
  | @check X rows idx ok nxt ih =>
    have s : Sound X := .check rows idx ok nxt
    by_cases k : stop i X
    · exact ⟨[],k,fun _ a => unique a k⟩
    obtain ⟨n,t⟩ := move s h k
    obtain ⟨u,w,_⟩ := ih (nonempty s h) n t.1
    have a : trace i X (n::u) := ⟨t,w⟩
    exact ⟨_,a,fun _ b => unique b a⟩

theorem finish (s : Sound X) (h : ¬gone i X) (p : trace i X u) :
    R (run op X u) = Order.succ (time i) ∧ R (op (run op X u) 0) = time i := by
  induction u generalizing X with
  | nil =>
    have t : stop i X := p
    have z : op X 0 = X.dropLast := by simp [op]
    have a := (live s).mp h
    have r := succ_eq s (nonempty s h) t.1
    rw [←z] at r
    rw [r,Order.lt_succ_iff] at a
    have b := le_antisymm ((graph i (s.next 0)).mp t.2) a
    exact ⟨r.trans (congrArg Order.succ b),b⟩
  | cons n u ih => exact ih (s.next n) p.1.1 p.2

/-- 每个被跳过的子图都是等秩答案的物理前缀。 -/
theorem skipped {n j : ℕ} (p : Path D X) (t : trace i X (n::u)) (l : j < n) :
    op X j <+: op (run op X (n::u)) 0 := by
  have s := sound030.ofPath p
  have a := s.next n
  have b := finish a t.1.1 t.2
  have d := a.paths.mp (show Generated op (op X n) (run op (op X n) u) from ⟨u,rfl⟩)
  exact TR.force_prefix (p.next j (s.always j))
    (d.next 0 ((a.ofPath d).always _)) (s.nested l.le)
    (((graph i (s.next _)).mp (t.1.2 _ l)).trans_eq b.2.symm)

end R5TriDepth
