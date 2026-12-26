import R5UpperSeedsNative

/-! 下界可单独导入。先在标准数上双向读出历史，再单独使用逐种子的模型结论。 -/
set_option autoImplicit false
namespace R5UpperAssembly
open BTBMS BTBMS.Scan BTBMS.Closure
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open OneY.PairPTO.ACA OmegaY.PTO.Sentence
open R4Forest.Histories (value represented)
open R5AdmissibleDomain R5UpperSeeds R5UpperKernel

/-- 只量化标准自然数序列。下标是历史码，允许非最小史。 -/
def Infinite (m : ℕ) := ∃ f : ℕ → ℕ, f 0 = zeroStep m ∧
  ∀ i, standard scanIndex (f i) (f (i+1))

theorem infinite_iff (m : ℕ) : Infinite m ↔
    ∃ f : ℕ → Forest, f 0 = seed m ∧ ∀ n, genuine (f (n+1)) (f n) := by
  rw [Infinite,standard_scan]
  constructor
  · rintro ⟨f,h,t⟩
    let read := fun i => (value (f i)).getD Tree.empty
    refine ⟨read,by simp [read,h,zeroStep_value],?_⟩
    intro i
    obtain ⟨x,y,u,v,g⟩ := next_genuine (t i)
    simpa only [read,u,v,Option.getD_some] using (show genuine y x from g)
  rintro ⟨f,h,t⟩
  choose a ha using fun i => (t i).2
  let g : ℕ → ℕ := Nat.rec (zeroStep m) (fun i prev => extend prev (a i))
  have eq (i : ℕ) : value (g i) = some (f i) := by
    induction i with
    | zero => rw [h]; exact zeroStep_value m
    | succ i ih =>
      have v := std_inL ((represented _).mpr ⟨_,ih⟩)
      exact (extend_value ih _).trans
        ((expand_eq_paperOp (t i).1 v.1 v.2.1 _).symm.trans (ha i))
  exact ⟨g,rfl,fun i => next_extend (n := a i) (eq i) (eq (i+1))⟩

theorem local_standard (m : ℕ) : LocalWO m ↔ ¬Infinite m := by
  rw [infinite_iff,local_iff_genuine]

theorem standard_iff : IsWellOrder BTBMS.Std BTBMS.Std.lt ↔
    ∀ m, 2 ≤ m → ¬Infinite m := by
  refine ⟨fun w m _ => (local_standard m).mp (global_iff.mp w m),fun h => globalWO ?_⟩
  intro m
  rcases Nat.lt_or_ge m 2 with l|l
  · obtain ⟨q,_,e⟩ := smallProof (m := m) (by omega)
    exact q.localWO e
  exact (local_standard m).mpr (h m l)

/-- 模型侧的运行在全标准结构中恰为固定扫描程序的无限运行。 -/
theorem ordinary_iff (G : Local.Ground ordinary) (m : ℕ) :
    native.Run m G ↔ Infinite m := by
  obtain ⟨z,s,p⟩ := History.raw_agree G.ar.raw Raw.standardModel
  have numEq (k : ℕ) : num G.ar.raw k = k := by
    induction k with
    | zero => exact z
    | succ k ih => rw [num,ih,s]; rfl
  change (∃ (f : ℕ → ℕ) (u : ℕ → Prop), (∀ i x, u (G.ar.raw.pair i x) ↔ f i = x) ∧
    f G.ar.raw.zero = num G.ar.raw (zeroStep m) ∧
    ∀ i, standard scanIndex (f i) (f (G.ar.raw.S i))) ↔ _
  rw [z,s,p,numEq]
  constructor
  · exact fun ⟨f,_,_,h,t⟩ => ⟨f,h,t⟩
  rintro ⟨f,h,t⟩
  refine ⟨f,fun i => f i.unpair.1 = i.unpair.2,?_,h,t⟩
  intro i x
  change f (Nat.pair i x).unpair.1 = (Nat.pair i x).unpair.2 ↔ _
  rw [Nat.unpair_pair]

theorem standard_stop {m : ℕ} (h : native.Stops m) : ¬Infinite m := by
  obtain ⟨G⟩ := Local.ground all_arithmetic (d := 0) (fun k p _ => all_ca k p.full)
  exact fun t => h ordinary G (ordinary_scheme G) (ordinary_W G) (fun a => a.trueOnN)
    ((ordinary_iff G m).mpr t)

/-- 可直接给 FairRun.strict_bound 第一个参数。无需内部检查器或证明带。 -/
theorem wo (higher : ∀ m, 2 ≤ m → native.Stops m) : IsWellOrder BTBMS.Std BTBMS.Std.lt :=
  standard_iff.mpr fun m l => standard_stop (higher m l)

/-- 同一比较程序。域的等价只在标准数上声称，一般模型只给单向包含。 -/
theorem indices {m : ℕ} (h : native.Stops m) : ∃ d,
    Proves (some d) rIndex ∧ (∀ i, standard d i i ↔ standard (dIndex m) i i) ∧
    ∀ {N : Type} [LinearOrder N] [Zero N] {P : ℕ → N → N → Prop} (_R : RawModel P)
      (i : N), P d i i → P (dIndex m) i i := by
  obtain ⟨q,⟨eq,sub⟩,pr⟩ := seedProof h
  refine ⟨q.d,eq ▸ (show Proves (some q.d) q.r from pr),fun i => ?_,
    fun R i a => (domain_model R m i i).mpr (sub R i a)⟩
  rw [(standard_indices m).2.1]
  exact q.dom i

end R5UpperAssembly
