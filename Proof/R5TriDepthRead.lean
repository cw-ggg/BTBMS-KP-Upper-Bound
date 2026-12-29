import R5TriDepthHigh

/-! 单行检验所需的表由逐项方程唯一确定。极限地址的内在判据。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace R5TriDepth
open IBLP IBLP.WF030 IBLP.Shift

variable {A : Type} (r : A → A → Prop)

def equations (t : ℕ → A → Prop) := ∀ i x, t i x ↔
  ∀ y, r y x → ∃ j, tick j i ∧ t j y

theorem certified (t : ℕ → A → Prop) : equations r t ↔ t = cleared r := by
  constructor
  · intro e
    funext i
    induction i using clock.wf.induction with
    | h i ih =>
      funext x
      apply propext
      rw [e,row]
      constructor
      · intro f y a
        obtain ⟨j,l,b⟩ := f y a
        exact ⟨j,l,ih j l ▸ b⟩
      intro f y a
      obtain ⟨j,l,b⟩ := f y a
      exact ⟨j,l,(ih j l).symm ▸ b⟩
  rintro rfl
  exact row r

variable {X : Diagram} {u v : List ℕ}

theorem extend_iff : common X (u ++ v) ↔ common X u ∧ common (run op X u) v := by
  induction u generalizing X with
  | nil => exact ⟨fun h => ⟨trivial,h⟩,fun h => h.2⟩
  | cons n u ih =>
    constructor
    · intro h
      exact ⟨⟨h.1,(ih.mp h.2).1⟩,(ih.mp h.2).2⟩
    intro h
    exact ⟨h.1.1,ih.mpr ⟨h.1.2,h.2⟩⟩

def longest (X : Diagram) (u : List ℕ) := stable X u ∧ ∀ k, ¬stable X (u ++ [k])

theorem maximal (p : Path D X) (h : total ≤ R X) : longest X u ↔ destination X u := by
  classical
  let Y := run op X u
  have s : Sound Y := sound030.ofPath (below_run p u)
  constructor
  · rintro ⟨f,b⟩
    refine ⟨(stable_iff p h).mp f,(graph cutCode s).mpr (le_of_not_gt ?_)⟩
    intro l
    rw [cut_time] at l
    obtain ⟨k,a,_⟩ := lt_step s l
    have t : ∃ j, ¬early (op Y j) := ⟨k,fun g => a.not_gt ((early_iff (s.next k)).mp g)⟩
    have w : turn Y (Nat.find t) :=
      ⟨Nat.find_spec t,fun _ j => not_not.mp (Nat.find_min t j)⟩
    exact b (Nat.find t) ((stable_iff p h).mpr
      (extend_iff.mpr ⟨(stable_iff p h).mp f,w,trivial⟩))
  intro d
  obtain ⟨a,e⟩ := (reached p h).mp d
  refine ⟨a,fun k g => ?_⟩
  have c : common Y [k] := (extend_iff.mp ((stable_iff p h).mp g)).2
  have ne : Y ≠ [] := by
    intro z
    have l : level 0 < R Y := (below _).trans_eq e.symm
    rw [z,rank_empty] at l
    exact (not_lt_of_ge bot_le) l
  exact c.1.1 ((early_iff (s.next k)).mpr ((step_lt s ⟨ne,k,rfl⟩).trans_eq e))

theorem comparable (a : common X u) (b : common X v) : u <+: v ∨ v <+: u := by
  induction u generalizing X v with
  | nil => exact .inl List.nil_prefix
  | cons m u ih => cases v with
    | nil => exact .inr List.nil_prefix
    | cons n v =>
      have e : m = n := le_antisymm (le_of_not_gt fun h => b.1.1 (a.1.2 _ h))
        (le_of_not_gt fun h => a.1.1 (b.1.2 _ h))
      subst n
      rcases ih a.2 b.2 with ⟨w,rfl⟩|⟨w,rfl⟩
      · exact .inl ⟨w,rfl⟩
      exact .inr ⟨w,rfl⟩

theorem ends (p : Path D X) (h : total ≤ R X) (a : longest X u) (b : stable X v)
    (t : u <+: v) : u = v := by
  obtain ⟨w,rfl⟩ := t
  cases w with
  | nil => exact (List.append_nil _).symm
  | cons n w =>
    have f := (stable_iff p h).mp b
    rw [show u ++ n :: w = (u ++ [n]) ++ w by simp] at f
    exact (a.2 n ((stable_iff p h).mpr (extend_iff.mp f).1)).elim

theorem limit_word (p : Path D X) (h : total ≤ R X) : ∃! u, longest X u := by
  obtain ⟨u,a⟩ := arrive p h
  have d := (maximal p h).mpr a
  refine ⟨u,d,fun v b => ?_⟩
  rcases comparable a.1 ((stable_iff p h).mp b.1) with r|r
  · exact (ends p h d b.1 r).symm
  exact ends p h b d.1 r

/-- 仅需要弱上界即可读出极限串，允许空串。 -/
theorem weak_level (weak : R5AdmissibleDomain.sizeS ≤ R Q) :
    ∃! u, longest Q u ∧ R (run op Q u) = total ∧
      ∀ k, ∃ N, ∀ m, N ≤ m → ∃ n w, k < n ∧ trace (stamp m) Q (u ++ n :: w) ∧
        op (run op Q u) k <+: run op Q (u ++ n :: w) := by
  have p : Path D Q := TR.seed_path 0
  have h := R5TRExtraComplete.perSeed.bound.trans weak
  obtain ⟨u,a,b⟩ := limit_word p h
  have d := (maximal p h).mp a
  exact ⟨u,⟨a,((reached p h).mp d).2,escapes p h d⟩,fun _ g => b _ g.1⟩

end R5TriDepth
