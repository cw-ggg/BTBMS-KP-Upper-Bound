import R5NewClock
import R5TriLowerLimit
import R5TriDepthShortest

/-! 普通 BTBMS 全域及其后继在原版 iBLP 中的最短地址。 -/
set_option autoImplicit false
noncomputable section
namespace R5NewLocated
open IBLP IBLP.WF030 IBLP.Shift R5TriDepth
open R5AdmissibleDomain (sizeS)
open R5KBandsIterate (Θ A)
open R5TriLower (Z T limitGraph)
open R5KTruthUpper (upperOrder)
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic

/-- 全域与三类理论的谱共用弱上界。后继严格低于 0303。 -/
theorem bounds :
    R J < OrdinalBridge.diagonalRank (R J) ∧ OrdinalBridge.diagonalRank (R J) < R Z ∧
    R Z < R T ∧ R T < R limitGraph ∧ R limitGraph < R OrdinalBridge.U ∧
    R limitGraph ≤ Θ ∧ Θ < A ∧ A < height R5KLowerGap.tip ∧
    height R5KLowerGap.tip < total ∧ total ≤ sizeS ∧
    sizeS ≤ R Q ∧ R Q = Fragments.size convention (Tagged.T 1) ∧
    R Q < R plus ∧ R plus = R Q + 1 ∧ R plus < R H ∧ R H < R D := by
  obtain ⟨a,b,c,d,e,f,g,h,k⟩ := R5TriLower.final
  exact ⟨a,b,c,d,e,f,g,h,k,R5NewClock.ordinary.1,R5NewClock.spectrum,
    (Joint.pi2_ca 0).2.symm,(Order.lt_succ _).trans_eq adjacent.1.symm,
    adjacent.1.trans (Order.succ_eq_add_one _),adjacent.2,step_lt sound030 ⟨by decide,3,rfl⟩⟩

theorem successors : total < total + 1 ∧ total + 1 ≤ sizeS + 1 ∧
    sizeS + 1 = upperOrder.otp ∧ upperOrder.otp ≤ R plus ∧ R plus < R H ∧ R H < R D := by
  rw [R5KTruthUpper.order_exact,← Order.succ_eq_add_one,← Order.succ_eq_add_one,adjacent.1]
  exact ⟨Order.lt_succ _,Order.succ_le_succ R5NewClock.ordinary.1,rfl,
    Order.succ_le_succ R5NewClock.spectrum,adjacent.1.symm.trans_lt adjacent.2,
    step_lt sound030 ⟨by decide,3,rfl⟩⟩

theorem below_D : total < R D := R5NewClock.bound.trans_lt (step_lt sound030 ⟨by decide,2,rfl⟩)

/-- 在 0302 的后继图上两行都仍存。在 0302 上恰好检验等号是否成立。 -/
theorem tests : ¬gone cutCode plus ∧ ¬gone topCode plus ∧
    (gone cutCode Q ↔ total = R Q) ∧ (gone topCode Q ↔ sizeS = R Q) := by
  have eq : Fragments.size convention (Tagged.T 1) = R Q := (Joint.pi2_ca 0).2
  obtain ⟨a,b,c,d⟩ := R5TriDepth.tests
  rw [eq] at a b
  refine ⟨c.mpr R5NewClock.bound,a.mpr R5NewClock.spectrum,?_,?_⟩
  · rw [← not_iff_not,d]
    exact R5NewClock.bound.lt_iff_ne
  rw [← not_iff_not,b]
  exact R5NewClock.spectrum.lt_iff_ne

/-- 唯一有效证书的两行在后继图上均有值。在 0302 上，空格恰对应端点等号。 -/
theorem certificate : ∃! c : Certificate, valid c ∧
    c.diagrams.blocked c.index plus ≠ none ∧ c.diagrams.blocked topCode plus ≠ none ∧
    (c.diagrams.blocked c.index Q = none ↔ total = R Q) ∧
    (c.diagrams.blocked topCode Q = none ↔ sizeS = R Q) := by
  obtain ⟨c,h,k⟩ := R5TriDepth.certificate
  have e := (read_both h.1 h.2.1).1
  refine ⟨c,⟨h,?_⟩,fun _ u => k _ u.1⟩
  change (¬c.diagrams.yes c.index plus) ∧ (¬c.diagrams.yes topCode plus) ∧
    (c.diagrams.yes c.index Q ↔ _) ∧ (c.diagrams.yes topCode Q ↔ _)
  rw [e,extract h]
  exact tests

/-- 22 步是 0302 的后继图的全局最短长度。 -/
theorem plus_optimal : total < R plus ∧ sizeS < R plus ∧
    (R plus = total + 1 ↔ total = R Q) ∧
    fromLimit 0 ([3,0,3,0,0] ++ List.replicate 16 1) = plus ∧
    ∀ i w, fromLimit i w = plus → 22 ≤ 1 + w.length := by
  have h : R Q < R plus := (Order.lt_succ _).trans_eq adjacent.1.symm
  refine ⟨R5NewClock.bound.trans_lt h,R5NewClock.spectrum.trans_lt h,?_,R5TriDepth.plus_optimal⟩
  rw [adjacent.1,← Order.succ_eq_add_one,Order.succ_injective.eq_iff,eq_comm]

/-- 首下标也计一步。竞争串的首下标任意。两个实际终图相差一次删尾。 -/
theorem optimum :
    ∃ u v, longest D u ∧ trace cutCode D v ∧
    fromLimit 0 ([3,0] ++ u) = run op D u ∧ fromLimit 0 ([3,0] ++ v) = run op D v ∧
    R (run op D u) = total ∧ R (run op D v) = total + 1 ∧
    op (run op D v) 0 = run op D u ∧
    (∀ i w, fromLimit i w = run op D u → 3 + u.length ≤ 1 + w.length) ∧
    (∀ i w, fromLimit i w = run op D v → 3 + v.length ≤ 1 + w.length) ∧
    u.length ≤ v.length + 1 := by
  obtain ⟨u,v,a,b,e,f,g,h,k⟩ := R5TriDepth.optimum below_D
  have entryD (w : List ℕ) : fromLimit 0 ([3,0] ++ w) = run op D w := by
    rw [fromLimit,entry0,run,List.foldl_append,List.foldl_cons,List.foldl_cons,List.foldl_nil,I030]
    rfl
  rw [entryD] at e f
  have l := (live (i := cutCode) sound030).mpr (cut_time.trans_lt below_D)
  have z := (finish sound030 l b).2.trans cut_time
  have p := below_run (.here D) v
  exact ⟨u,v,a,b,entryD _,entryD _,e,f.trans (Order.succ_eq_add_one _),
    TR.same_rank (p.next 0 ((sound030.ofPath p).always _)) (below_run (.here D) u)
      (z.trans e.symm),g,h,k⟩

/-- 可达图由秩唯一确定。两图的秩均为原版严格初段的序型。 -/
theorem native :
    ∃! Y, ∃ p : Path D Y, @Ordinal.type _ (priorTo Y) (order_below p) = total + 1 ∧
      ∃ q : Path D (op Y 0), @Ordinal.type _ (priorTo (op Y 0)) (order_below q) = total ∧
        ∀ X, Path D X → R X = total → X = op Y 0 := by
  obtain ⟨u,v,_,_,_,_,e,f,g,_⟩ := optimum
  have p := below_run (.here D) v
  have q := p.next 0 ((sound030.ofPath p).always _)
  have z := (congrArg R g).trans e
  refine ⟨_,⟨p,(strict_rank p).trans f,q,(strict_rank q).trans z,
    fun _ s h => TR.same_rank s q (h.trans z.symm)⟩,?_⟩
  rintro Y ⟨s,h,_⟩
  exact TR.same_rank s p ((strict_rank s).symm.trans (h.trans f.symm))

/-- 0302 内的最长稳定前缀通过最短路检验，允许空串。 -/
theorem at_Q : ∃! u, longest Q u ∧ R (run op Q u) = total ∧
    Star.certificate (run op Q u) Q u = true ∧
    (∀ v, R (run op Q v) = total → u.length ≤ v.length) ∧
    (u = [] ↔ total = R Q) ∧
    ∀ k, ∃ N, ∀ m, N ≤ m → ∃ n w, k < n ∧ trace (stamp m) Q (u ++ n :: w) ∧
      op (run op Q u) k <+: run op Q (u ++ n :: w) := by
  have p : Path D Q := TR.seed_path 0
  have h : total ≤ R Q := R5NewClock.bound
  obtain ⟨u,⟨a,e,g⟩,_⟩ := weak_level R5NewClock.spectrum
  have s (v) := stable_shortest (v := v) p h a
  refine ⟨u,⟨a,e,common_test p h ((maximal p h).mp a).1,s,⟨?_,?_⟩,g⟩,
    fun _ t => (limit_word p h).unique t.1 a⟩
  · rintro rfl
    exact e.symm
  intro b
  exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (s [] b.symm))

/-- 从 0302 的后继图同时取两个最小严格上端。两串都最短。 -/
theorem joint : ∃ u v, trace cutCode plus u ∧ trace topCode plus v ∧
    R (run op plus u) = total + 1 ∧ R (run op plus v) = sizeS + 1 ∧
    R (run op plus u) ≤ R (run op plus v) ∧ R (run op plus v) ≤ R plus ∧
    Path (run op plus v) (run op plus u) ∧
    R (op (run op plus u) 0) = total ∧ R (op (run op plus v) 0) = sizeS ∧
    (u = v ↔ total = sizeS) ∧ (u = [] ↔ total = R Q) ∧ (v = [] ↔ sizeS = R Q) ∧
    (∀ w, R (run op plus w) = total + 1 → u.length ≤ w.length) ∧
    (∀ w, R (run op plus w) = sizeS + 1 → v.length ≤ w.length) := by
  have p : Path D plus := TR.Z_path 0 16
  have s := sound030.ofPath p
  obtain ⟨a,b,_⟩ := tests
  obtain ⟨u,t,_⟩ := (finite s a)
  obtain ⟨v,r,_⟩ := (finite s b)
  obtain ⟨e,f⟩ := finish s a t
  obtain ⟨g,h⟩ := finish s b r
  have su (w) := strict_shortest (v := w) p a t
  have sv (w) := strict_shortest (v := w) p b r
  rw [cut_time,Order.succ_eq_add_one] at e
  rw [top_time,Order.succ_eq_add_one] at g
  rw [cut_time] at f
  rw [top_time] at h
  simp only [cut_time,top_time,Order.succ_eq_add_one] at su sv
  have l := e.trans_le (successors.2.1.trans_eq g.symm)
  have z {w : List ℕ} {x : Ordinal.{0}} (k : R (run op plus w) = x + 1)
      (m : ∀ y, R (run op plus y) = x + 1 → w.length ≤ y.length) :
      w = [] ↔ x = R Q := by
    constructor
    · rintro rfl
      rw [← Order.succ_eq_add_one] at k
      exact Order.succ_injective (k.symm.trans adjacent.1)
    rintro rfl
    exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero
      (m [] (adjacent.1.trans (Order.succ_eq_add_one _))))
  refine ⟨u,v,t,r,e,g,l,g.trans_le (successors.2.2.1.trans_le successors.2.2.2.1),
    TR.order_path (below_run p v) (below_run p u) l,f,h,?_,z e su,z g sv,su,sv⟩
  constructor
  · rintro rfl
    exact f.symm.trans h
  intro eq
  rw [root_test.mpr eq] at t
  exact unique t r

/-- 两个后继都在 0302 内可达的充要条件。 -/
theorem joint_inside : sizeS < R Q ↔
    ∃ u v, trace cutCode Q u ∧ trace topCode Q v ∧
    R (run op Q u) = total + 1 ∧ R (run op Q v) = sizeS + 1 ∧
    R (run op Q u) ≤ R (run op Q v) ∧ R (run op Q v) < R Q ∧
    Path (run op Q v) (run op Q u) ∧
    R (op (run op Q u) 0) = total ∧ R (op (run op Q v) 0) = sizeS ∧
    (u = v ↔ total = sizeS) ∧
    (∀ w, R (run op Q w) = total + 1 → u.length ≤ w.length) ∧
    (∀ w, R (run op Q w) = sizeS + 1 → v.length ≤ w.length) := by
  constructor
  · intro h
    have p : Path D Q := TR.seed_path 0
    have a := R5TriDepth.tests.2.2.2.mpr (R5NewClock.ordinary.1.trans_lt h)
    have e : Fragments.size convention (Tagged.T 1) = R Q := (Joint.pi2_ca 0).2
    have b := R5TriDepth.tests.2.1.mpr (h.trans_eq e.symm)
    obtain ⟨u,v,t,r,f,g,i,j,k,l,m,n⟩ := R5TriDepth.joint (h.trans_eq e.symm)
    refine ⟨u,v,t,r,f.trans (Order.succ_eq_add_one _),g.trans (Order.succ_eq_add_one _),
      i,j,k,l,m,n,fun w d => strict_shortest p a t ?_,fun w d => strict_shortest p b r ?_⟩
    · rw [cut_time,Order.succ_eq_add_one,d]
    rw [top_time,Order.succ_eq_add_one,d]
  rintro ⟨_,_,_,_,_,f,_,g,_⟩
  exact ((Order.lt_succ _).trans_eq (Order.succ_eq_add_one _)).trans (f.symm.trans_lt g)

/-- 两个终图之间及通往下界的实际路径。0302 能否到达后继图由端点等号决定。 -/
theorem corridor : ∃ X Y, R X = total ∧ R Y = total + 1 ∧ op Y 0 = X ∧
    R limitGraph < R X ∧ Path X limitGraph ∧ Path Q X ∧ Path plus Y ∧
    (X = Q ↔ total = R Q) ∧ (Y = plus ↔ total = R Q) ∧
    (Path Q Y ↔ total < R Q) ∧ (R Y < R Q ↔ total < R Q) := by
  obtain ⟨u,v,_,_,_,_,e,f,g,_⟩ := optimum
  have x := below_run (.here D) u
  have y := below_run (.here D) v
  have q : Path D Q := TR.seed_path 0
  have p : Path D plus := TR.Z_path 0 16
  obtain ⟨_,_,_,_,_,l,m,n,t⟩ := R5TriLower.final
  have low := (l.trans_lt (m.trans (n.trans t))).trans_eq e.symm
  have high := f.trans_le (successors.2.1.trans (successors.2.2.1.trans_le successors.2.2.2.1))
  have eq : R (run op D v) = Order.succ total := f.trans (Order.succ_eq_add_one _).symm
  refine ⟨_,_,e,f,g,low,TR.order_path x R5TriLower.limit_path low.le,
    TR.order_path q x (e.trans_le R5NewClock.bound),TR.order_path p y high,
    ⟨fun h => e.symm.trans (congrArg R h),fun h => TR.same_rank x q (e.trans h)⟩,
    ⟨fun h => plus_optimal.2.2.1.mp ((congrArg R h).symm.trans f),
      fun h => TR.same_rank y p (f.trans (plus_optimal.2.2.1.mpr h).symm)⟩,?_,?_⟩
  · exact ⟨fun h => Order.succ_le_iff.mp (eq.symm.trans_le (Star.down q h)),
      fun h => TR.order_path q y (eq.trans_le (Order.succ_le_of_lt h))⟩
  refine ⟨fun h => (Order.lt_succ _).trans (eq.symm.trans_lt h),fun h => ?_⟩
  obtain ⟨_,⟨_,_,_,a,b,_⟩,_⟩ := interior (R5TriDepth.tests.2.2.2.mpr h)
  rw [cut_time] at a
  exact (eq.trans a.symm).trans_lt b

end R5NewLocated
