import R5TriDepthWalk

/-! 逐种子取第一个严格盖住种子秩的孩子。稳定前缀只须弱盖住极限。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace R5TriDepth
open R5AdmissibleDomain R5TRExtraComplete
open IBLP IBLP.WF030 IBLP.Shift Ordinal
attribute [local instance] ordinary clock

abbrev seedAt (m : ℕ) := inclusion m (tip m)
abbrev level (m : ℕ) := height (seedAt m)

theorem below (m : ℕ) : level m < total := typein_lt_type BTBMS.Std.lt _

theorem increasing : StrictMono level := fun _ _ h =>
  (typein_lt_typein BTBMS.Std.lt).mpr (seed_strict h)

theorem crosses {a : Ordinal.{0}} (h : a < total) : ∃ m, a < level m := by
  obtain ⟨x,rfl⟩ := typein_surj BTBMS.Std.lt h
  obtain ⟨m,t⟩ := cofinal x
  exact ⟨m,(typein_lt_typein BTBMS.Std.lt).mpr t⟩

def stamp (m : ℕ) := (earlier_time ((below m).trans_eq cut_time.symm)).choose

theorem stamp_time (m : ℕ) : time (stamp m) = level m :=
  (earlier_time ((below m).trans_eq cut_time.symm)).choose_spec.2

theorem stamp_test (m i : ℕ) : i = stamp m ↔
    past i (zeroStep m) ∧ ∀ j, tick j i → ¬past j (zeroStep m) := by
  have e (k) : past k (zeroStep m) ↔ level m ≤ time k :=
    forest k (x := seedAt m) (zeroStep_value m)
  constructor
  · rintro rfl
    exact ⟨(e _).mpr (stamp_time _).ge,fun j l h => ((e j).mp h).not_gt
      (((typein_lt_typein tick).mpr l).trans_eq (stamp_time _))⟩
  rintro ⟨p,q⟩
  apply (typein tick).toRelEmbedding.injective
  refine Eq.trans (b := level m) (le_antisymm (le_of_not_gt ?_) ((e _).mp p)) (stamp_time _).symm
  intro h
  obtain ⟨j,t,u⟩ := earlier_time h
  exact q j t ((e j).mpr u.ge)

variable {X : Diagram} {n : ℕ} {u : List ℕ}

def early (X : Diagram) := ∃ i, tick i cutCode ∧ gone i X

theorem early_iff (s : Sound X) : early X ↔ R X < total := by
  rw [←cut_time]
  exact prior_row Child (R X) (fun i _ => graph i s)

def turn (X : Diagram) (n : ℕ) := ¬early (op X n) ∧ ∀ j, j < n → early (op X j)

theorem later (p : Path D X) : turn X n ↔
    ∃ N, ∀ m, N ≤ m → nextAt (stamp m) X n := by
  have s := sound030.ofPath p
  have e (j m) : gone (stamp m) (op X j) ↔ R (op X j) ≤ level m := by
    rw [graph _ (s.next _),stamp_time]
  constructor
  · rintro ⟨a,b⟩
    have l : total ≤ R (op X n) := not_lt.mp (fun t => a ((early_iff (s.next _)).mpr t))
    have f : ∃ N, ∀ j, j < n → R (op X j) ≤ level N := by
      cases n with
      | zero => exact ⟨0,fun _ h => (Nat.not_lt_zero _ h).elim⟩
      | succ k =>
        obtain ⟨m,t⟩ := crosses ((early_iff (s.next k)).mp (b _ (Nat.lt_succ_self _)))
        exact ⟨m,fun _ h => (Star.down (p.next k (s.always k))
          (Path.ofPrefix (s.nested (Nat.le_of_lt_succ h)))).trans t.le⟩
    obtain ⟨N,d⟩ := f
    exact ⟨N,fun m h => ⟨fun v => (below m).not_ge (l.trans ((e _ _).mp v)),
      fun j u => (e _ _).mpr ((d j u).trans (increasing.monotone h))⟩⟩
  rintro ⟨N,d⟩
  refine ⟨fun t => ?_,fun j h => (early_iff (s.next _)).mpr
    (((e j N).mp ((d N le_rfl).2 j h)).trans_lt (below N))⟩
  obtain ⟨m,l⟩ := crosses ((early_iff (s.next n)).mp t)
  exact (d (max N m) (le_max_left ..)).1 ((e _ _).mpr
    (l.le.trans (increasing.monotone (le_max_right ..))))

def common (X : Diagram) (u : List ℕ) : Prop :=
  List.rec (motive := fun _ => Diagram → Prop) (fun _ => True)
    (fun n _ t Y => turn Y n ∧ t (op Y n)) u X

def stable (X : Diagram) (u : List ℕ) := ∃ N, ∀ m, N ≤ m →
  ∃ w, trace (stamp m) X (u ++ w)

theorem stable_iff (p : Path D X) (h : total ≤ R X) : stable X u ↔ common X u := by
  induction u generalizing X with
  | nil =>
    refine ⟨fun _ => trivial,fun _ => ⟨0,fun m _ => ?_⟩⟩
    have s := sound030.ofPath p
    exact (finite s ((live s).mpr ((stamp_time m).trans_lt ((below m).trans_le h)))).exists
  | cons n u ih =>
    have s := sound030.ofPath p
    have q := p.next n (s.always n)
    have ht (a : turn X n) : total ≤ R (op X n) :=
      not_lt.mp fun t => a.1 ((early_iff (s.next n)).mpr t)
    constructor
    · rintro ⟨N,d⟩
      have a : turn X n := (later p).mpr ⟨N,fun m l => (d m l).choose_spec.1⟩
      exact ⟨a,(ih q (ht a)).mp ⟨N,fun m l => ⟨_,(d m l).choose_spec.2⟩⟩⟩
    intro r
    obtain ⟨N,d⟩ := (later p).mp r.1
    obtain ⟨M,g⟩ := (ih q (ht r.1)).mpr r.2
    refine ⟨max N M,fun m l => ?_⟩
    obtain ⟨w,t⟩ := g m ((le_max_right ..).trans l)
    exact ⟨w,d m ((le_max_left ..).trans l),t⟩

/-- 到达判据只用同一张表的严格过去和当前行。 -/
def destination (X : Diagram) (u : List ℕ) := common X u ∧ gone cutCode (run op X u)

theorem common_bound (s : Sound X) (h : total ≤ R X) (a : common X u) :
    total ≤ R (run op X u) := by
  induction u generalizing X with
  | nil => exact h
  | cons n u ih =>
    exact ih (s.next n)
      (not_lt.mp fun l => a.1.1 ((early_iff (s.next _)).mpr l)) a.2

theorem arrive (p : Path D X) (h : total ≤ R X) :
    ∃ u, destination X u := by
  classical
  have s := sound030.ofPath p
  clear p
  induction s with
  | @check X rows idx ok nxt ih =>
    have s : Sound X := .check rows idx ok nxt
    rcases h.eq_or_lt with e|e
    · exact ⟨[],trivial,(graph cutCode s).mpr (e.symm.trans cut_time.symm).le⟩
    obtain ⟨n,l,ne⟩ := lt_step s e
    have t : ∃ j, ¬ early (op X j) := ⟨n,fun a => l.not_gt ((early_iff (s.next n)).mp a)⟩
    have a : turn X (Nat.find t) :=
      ⟨Nat.find_spec t,fun _ b => not_not.mp (Nat.find_min t b)⟩
    obtain ⟨w,b,c⟩ := ih ne (Nat.find t)
      (not_lt.mp fun r => a.1 ((early_iff (s.next _)).mpr r))
    exact ⟨Nat.find t :: w,⟨a,b⟩,c⟩

theorem reached (p : Path D X) (h : total ≤ R X) :
    destination X u ↔ stable X u ∧ R (run op X u) = total := by
  rw [destination,stable_iff p h,graph _ (sound030.ofPath (below_run p u)),cut_time]
  exact and_congr_right fun a => ⟨fun t => le_antisymm t (common_bound (sound030.ofPath p) h a),
    fun e => e.le⟩

theorem split {m : ℕ} {w : List ℕ} (t : trace m X (u ++ w)) :
    trace m (run op X u) w := by
  induction u generalizing X with
  | nil => exact t
  | cons n u ih => exact ih t.2

theorem segment (p : Path D X) (h : total ≤ R X) (m : ℕ) (t : trace (stamp m) X u) :
    R (run op X u) = segmentType m (perSeed.localWO m) ∧ R (run op X u) < total := by
  have s := sound030.ofPath p
  have a := (finish s ((live s).mpr ((stamp_time m).trans_lt ((below m).trans_le h))) t).1
  rw [stamp_time] at a
  exact ⟨a.trans (closed_eq R5TRExtraComplete.globalWO m _).symm,
    a.trans_lt ((Order.succ_le_of_lt (increasing (Nat.lt_succ_self m))).trans_lt (below _))⟩

/-- 最长稳定前缀以后至少还走一步，下一步下标趋于无穷。
    每个固定孩子最终都是种子闭段图的物理前缀。 -/
theorem escapes (p : Path D X) (h : total ≤ R X) (d : destination X u) (k : ℕ) :
    ∃ N, ∀ m, N ≤ m → ∃ n w, k < n ∧ trace (stamp m) X (u ++ n :: w) ∧
      op (run op X u) k <+: run op X (u ++ n :: w) := by
  let Y := run op X u
  have q := below_run p u
  have s := sound030.ofPath q
  obtain ⟨⟨N,f⟩,e⟩ := (reached p h).mp d
  have b : Y ≠ [] := by
    intro z
    have l : level 0 < R Y := (below 0).trans_eq e.symm
    rw [z,rank_empty] at l
    exact (not_lt_of_ge bot_le) l
  have t : R (op Y k) < total := (step_lt s ⟨b,k,rfl⟩).trans_eq e
  obtain ⟨M,g⟩ := crosses t
  refine ⟨max N M,fun m l => ?_⟩
  obtain ⟨w,a⟩ := f m ((le_max_left ..).trans l)
  have z := segment p h m a
  have c : R (op Y k) < level m := g.trans_le (increasing.monotone ((le_max_right ..).trans l))
  have o : R (op Y k) ≤ R (run op X (u ++ w)) := by
    rw [z.1,closed_eq R5TRExtraComplete.globalWO m]
    exact c.le.trans (Order.le_succ _)
  cases w with
  | nil => exact (z.2.ne (by rw [List.append_nil,e])).elim
  | cons n w =>
    have j : k < n := by
      by_contra! r
      have a' := (split a).1.1
      exact a' ((graph _ (s.next n)).mpr (((Star.down (q.next k (s.always k))
        (Path.ofPrefix (s.nested r))).trans c.le).trans_eq (stamp_time m).symm))
    refine ⟨n,w,j,a,?_⟩
    have v : run op X (u ++ n :: w) = run op (op Y n) w := by
      simp only [Y,run,List.foldl_append,List.foldl_cons]
    rw [v] at o ⊢
    exact TR.force_prefix (q.next k (s.always k))
      ((s.next n).paths.mp ⟨w,rfl⟩) (s.nested j.le) o

end R5TriDepth
