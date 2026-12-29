import R5TriDepthCheck
import KPLevels.Location

/-! 所得严格上端地址与稳定地址都通过上游有限最短路检验。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace R5TriDepth
open IBLP IBLP.WF030 IBLP.Shift
variable {X Y : Diagram} {u v : List ℕ} {i n : ℕ}

theorem test (p : Path D X) (t : Path (op X n) Y) (_h : n ≠ 0)
    (l : R (op X (n-1)) < R Y) : Star.initialTest (op X (n-1)) Y = true := by
  have s := sound030.ofPath p
  have f := TR.force_prefix (p.next (n-1) (s.always _)) t
    (s.nested (Nat.sub_le _ _)) l.le
  exact TR.proper_test f (lt_of_not_ge fun a => l.ne (congrArg R (f.eq_of_length_le a)))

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
    exact test p ((s.next n).paths.mp ⟨u,rfl⟩) b
      (a.trans_lt ((Order.lt_succ _).trans_eq z.symm))

theorem common_test (p : Path D X) (h : total ≤ R X) (t : common X u) :
    Star.certificate (run op X u) X u = true := by
  induction u generalizing X with
  | nil => simp [Star.certificate,run]
  | cons n u ih =>
    have s := sound030.ofPath p
    have ne : X ≠ [] := by
      intro e
      have l := (below 0).trans_le h
      rw [e,rank_empty] at l
      exact (not_lt_of_ge bot_le) l
    have k : total ≤ R (op X n) := not_lt.mp fun l => t.1.1 ((early_iff (s.next _)).mpr l)
    simp only [Star.certificate,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
    refine ⟨⟨ne,or_iff_not_imp_left.mpr fun b => ?_⟩,
      ih (p.next n (s.always n)) k t.2⟩
    have a := (early_iff (s.next (n-1))).mp (t.1.2 _ (by omega))
    exact test p ((s.next n).paths.mp ⟨u,rfl⟩) b
      (a.trans_le (common_bound (X := op X n) (u := u) (s.next n) k t.2))

theorem strict_shortest (p : Path D X) (h : ¬gone i X) (t : trace i X u)
    (e : R (run op X v) = Order.succ (time i)) : u.length ≤ v.length :=
  (Star.shortest p (strict_test p h t)).2 v (TR.same_rank (below_run p v) (below_run p u)
    (e.trans (finish (sound030.ofPath p) h t).1.symm))

theorem stable_shortest (p : Path D X) (h : total ≤ R X) (t : longest X u)
    (e : R (run op X v) = total) : u.length ≤ v.length := by
  have d := (maximal p h).mp t
  exact (Star.shortest p (common_test p h d.1)).2 v (TR.same_rank (below_run p v) (below_run p u)
    (e.trans ((reached p h).mp d).2.symm))

theorem base_lt : R IBLP.B < total := by
  have l := GapStudy.Separation.Schema.K_window.1
  rw [from02] at l
  obtain ⟨a,b,e,f,g,h⟩ := R5KFairOrdinary.addresses
  have q : R5KFairOrdinary.W ≤ R5KFairOrdinary.W ^ R5KFairOrdinary.W := by
    exact Ordinal.left_le_opow _ (bot_le.trans_lt l)
  exact l.trans_le (q.trans (a.le.trans ((le_self_add.trans b).trans
    (e.le.trans (f.le.trans (g.le.trans h.le))))))

theorem no_prefix (p : Path D Y) (l : R IBLP.B < R Y) (h : R Y < R D) :
    ¬(D <+: Y) ∧ ¬(I0 <+: Y) := by
  have k : IBLP.B <+: D := by decide
  have b := TR.force_prefix Path.belowB p k l.le
  constructor
  · exact fun d => h.not_ge (Star.down p (Path.ofPrefix d))
  intro q
  have a := lineInitial q (i:=4) (by decide) (by decide)
  have c := lineInitial b (i:=4) (by decide) (by decide)
  exact (by decide : line I0 4 ≠ line IBLP.B 4) (a.symm.trans c)

/-- 从任意 Limit 地址剥出 D 以下的串，至少省去 030 中的两个后续下标。 -/
theorem strip (p : Path D Y) (l : R IBLP.B < R Y) (h : R Y < R D)
    (t : run op I0 v = Y) : ∃ a, run op D a = Y ∧ a.length + 2 ≤ v.length := by
  have d := no_prefix p l h
  cases v with
  | nil => exact (d.2 (t ▸ List.prefix_refl _)).elim
  | cons k v =>
    have small : ∀ Z : Diagram, Z <+: IBLP.B → run op Z v = Y → False := by
      intro Z b a
      have z := Path.belowB.trans (Path.ofPrefix b)
      exact l.not_ge ((Star.down z ((sound030.ofPath z).paths.mp ⟨v,a⟩)).trans
        (Star.down Path.belowB (Path.ofPrefix b)))
    change run op (op I0 k) v = Y at t
    match k with
    | 0 => exact (small base (List.prefix_iff_eq_take.mpr rfl) t).elim
    | 1 =>
      rw [show op I0 1 = four by decide] at t
      exact (small four (List.prefix_iff_eq_take.mpr rfl) t).elim
    | 2 =>
      rw [I02] at t
      exact (small IBLP.B (List.prefix_refl _) t).elim
    | j+3 =>
      cases v with
      | nil =>
        have a : op I0 (j+3) = Y := t
        exact (d.1 (a ▸ aboveD j)).elim
      | cons m v =>
        rcases Star.peel v (keepPrefix (aboveD j) (TR.not_D j) m) t with q|⟨w,k,e⟩
        · exact (d.1 q).elim
        exact ⟨w,e,by simp only [List.length_cons];omega⟩

theorem absolute (t : Star.certificate Y D u = true) (l : R IBLP.B < R Y) (h : R Y < R D) :
    fromLimit 0 ([3,0] ++ u) = Y ∧
      ∀ i v, fromLimit i v = Y → 3 + u.length ≤ 1 + v.length := by
  have a := Star.shortest (.here _) t
  have p := sound030.paths.mp (show Generated op D Y from ⟨u,a.1⟩)
  constructor
  · rw [fromLimit,entry0,run,List.foldl_append,List.foldl_cons,List.foldl_cons,List.foldl_nil,I030]
    exact a.1
  intro i v b
  have sub : I0 <+: entry (i+2) := by rw [←entry0];exact entry_prefix (by omega)
  rcases Star.peel v sub b with q|⟨w,k,e⟩
  · exact ((no_prefix p l h).2 q).elim
  obtain ⟨z,r,s⟩ := strip p l h e
  have := a.2 z r
  omega

theorem optimum (h : total < R D) :
    ∃ u v, longest D u ∧ trace cutCode D v ∧
    R (fromLimit 0 ([3,0] ++ u)) = total ∧ R (fromLimit 0 ([3,0] ++ v)) = Order.succ total ∧
    (∀ i w, fromLimit i w = run op D u → 3 + u.length ≤ 1 + w.length) ∧
    (∀ i w, fromLimit i w = run op D v → 3 + v.length ≤ 1 + w.length) ∧
    u.length ≤ v.length + 1 := by
  have p : Path D D := .here _
  obtain ⟨w,a,_⟩ := limit_word p h.le
  have c := (maximal p h.le).mp a
  have e := ((reached p h.le).mp c).2
  have l := (live (i := cutCode) sound030).mpr (cut_time.trans_lt h)
  obtain ⟨z,b,_⟩ := finite sound030 l
  obtain ⟨f,g⟩ := finish sound030 l b
  rw [cut_time] at f g
  have m : Order.succ total < R D := by
    have t := h
    rw [expand_lim sound030 (by decide),Ordinal.lt_iSup_iff] at t
    obtain ⟨n,t⟩ := t
    exact (Order.succ_le_of_lt t).trans_lt (step_lt sound030 ⟨by decide,n+2,rfl⟩)
  obtain ⟨r,s⟩ := absolute (common_test p h.le c.1) (base_lt.trans_eq e.symm) (e.trans_lt h)
  obtain ⟨t,x⟩ := absolute (strict_test p l b) ((base_lt.trans (Order.lt_succ _)).trans_eq f.symm)
    (f.trans_lt m)
  have j : R (run op D (z ++ [0])) = total := by rw [run,List.foldl_append];exact g
  exact ⟨w,z,a,b,(congrArg R r).trans e,(congrArg R t).trans f,s,x,
    by simpa using stable_shortest p h.le a j⟩


/-- 允许从 Limit 任取第一个下标，也不能少于二十二步。 -/
theorem plus_optimal : fromLimit 0 ([3,0,3,0,0] ++ List.replicate 16 1) = plus ∧
    ∀ i w, fromLimit i w = plus → 22 ≤ 1 + w.length := by
  have c : Star.certificate plus D ([3,0,0] ++ List.replicate 16 1) = true := by
    rw [List.cons_append,Star.certificate,Bool.and_eq_true,Bool.and_eq_true,Bool.or_eq_true]
    refine ⟨⟨by decide,.inr ?_⟩,?_⟩
    · change Star.initialTest Q plus = true
      rw [literal.2.1]
      exact TR.proper_test (List.prefix_append _ _) (by simp)
    change Star.certificate plus H (List.replicate 2 0 ++ List.replicate 16 1) = true
    apply TR.zeros_cert
    · rw [TR.first_step];simp
    apply TR.ones_cert
    · rfl
    · rw [literal.2.1];simp
    · rw [TR.first_step,literal.2.1];simp [Q]
    · rw [TR.first_step,List.dropLast_concat,literal.2.1];exact List.prefix_append _ _
  have k : R IBLP.B < R Q := proper_lt (sound030.ofPath (TR.seed_path 0))
    (by rw [Q,TR.seed_eq,TR.layers_next,TR.layers_zero];exact List.prefix_append _ _) (by
      intro q
      have a := TR.seed_len 0
      change Q.length + 1 = 8 at a
      rw [←q] at a
      exact (by decide : ¬ IBLP.B.length + 1 = 8) a)
  have g : R IBLP.B < R plus := k.trans ((Order.lt_succ _).trans_eq adjacent.1.symm)
  have h : R plus < R D := adjacent.2.trans (step_lt sound030 ⟨by decide,3,rfl⟩)
  exact ⟨literal.1,(absolute c g h).2⟩

end R5TriDepth
