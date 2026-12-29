import R5AddressLength

/-! 沿原版基本列取首个秩严格超过给定序数的孩子。 -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace R5Address
open IBLP IBLP.WF030 IBLP.Shift
variable {i : Ordinal.{0}} {X : Diagram} {u v : List ℕ}

abbrev gone (i : Ordinal.{0}) (X : Diagram) := R X ≤ i

theorem graph (i : Ordinal.{0}) (_s : Sound X) : gone i X ↔ R X ≤ i := Iff.rfl

def stop (i : Ordinal.{0}) (X : Diagram) := (active X).pivot = 0 ∧ gone i (op X 0)

def nextAt (i : Ordinal.{0}) (X : Diagram) (n : ℕ) :=
  ¬gone i (op X n) ∧ ∀ j, j < n → gone i (op X j)

def trace (i : Ordinal.{0}) (X : Diagram) (u : List ℕ) : Prop :=
  List.rec (motive := fun _ => Diagram → Prop) (stop i)
    (fun n _ t Y => nextAt i Y n ∧ t (op Y n)) u X

theorem live (s : Sound X) : ¬gone i X ↔ i < R X := by rw [graph i s,not_le]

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
    R (run op X u) = Order.succ (i) ∧ R (op (run op X u) 0) = i := by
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

theorem strict_test (p : Path D X) (h : ¬gone i X) (t : trace i X u) :
    Star.certificate (run op X u) X u = true := by
  induction u generalizing X with
  | nil => simp [Star.certificate,run]
  | cons n u ih =>
    have s := sound030.ofPath p
    simp only [Star.certificate,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
    refine ⟨⟨nonempty s h,or_iff_not_imp_left.mpr fun b => ?_⟩,
      ih (p.next n (s.always n)) t.1.1 t.2⟩
    have a := (graph i (s.next (n-1))).mp (t.1.2 _ (by omega))
    have z := (finish (s.next n) t.1.1 t.2).1
    exact R5TriDepth.test p ((s.next n).paths.mp ⟨u,rfl⟩) b
      (a.trans_lt ((Order.lt_succ _).trans_eq z.symm))

theorem strict_shortest (p : Path D X) (h : ¬gone i X) (t : trace i X u)
    (e : R (run op X v) = Order.succ (i)) : u.length ≤ v.length :=
  (Star.shortest p (strict_test p h t)).2 v (TR.same_rank (below_run p v) (below_run p u)
    (e.trans (finish (sound030.ofPath p) h t).1.symm))

end R5Address
