import R5TriDepthRead

/-! 只需对自然数与有限图逐项检验。无须把序数或超限递归的计算结果作为检验器。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace R5TriDepth
open IBLP IBLP.WF030 IBLP.Shift R5AdmissibleDomain

/-- `none` 的否定答复按每个候选数分别核验。 -/
def least (p : ℕ → Prop) : Option ℕ → Prop
  | none => ∀ n, ¬ p n
  | some n => p n ∧ ∀ k, k < n → ¬p k

theorem least_unique (p : ℕ → Prop) : ∃! z, least p z := by
  classical
  by_cases t : ∃ n, p n
  · refine ⟨some (Nat.find t),⟨Nat.find_spec t,fun _ h => Nat.find_min t h⟩,?_⟩
    rintro (_|n) a
    · exact (a _ (Nat.find_spec t)).elim
    exact congrArg some (le_antisymm (le_of_not_gt fun h => a.2 _ h (Nat.find_spec t))
      (Nat.find_min' t a.1))
  refine ⟨none,not_exists.mp t,?_⟩
  rintro (_|n) a
  · rfl
  exact (t ⟨n,a.1⟩).elim

theorem none_iff {p : ℕ → Prop} {z : Option ℕ} (h : least p z) :
    z = none ↔ ∀ n, ¬p n := by
  cases z with
  | none => exact ⟨fun _ => h,fun _ => rfl⟩
  | some n => exact ⟨by simp,fun a => (a _ h.1).elim⟩

variable {A : Type}

structure Record (A : Type) where
  blocked : ℕ → A → Option ℕ
  found : ℕ → A → ℕ → Option ℕ

def Record.yes (c : Record A) (i : ℕ) (x : A) := c.blocked i x = none

variable (edge : A → ℕ → Option A)

def seen (t : ℕ → A → Prop) (i : ℕ) (x : A) (n j : ℕ) :=
  tick j i ∧ (match edge x n with | none => False | some y => t j y)

def bad (f : ℕ → A → ℕ → Option ℕ) (i : ℕ) (x : A) (n : ℕ) :=
  edge x n ≠ none ∧ f i x n = none

def checks (c : Record A) :=
  (∀ i x n, least (seen edge c.yes i x n) (c.found i x n)) ∧
  ∀ i x, least (bad edge c.found i x) (c.blocked i x)

variable (r : A → A → Prop) (spec : ∀ x y, r y x ↔ ∃ n, edge x n = some y)
include spec

theorem resolve (t : ℕ → A → Prop) (c : Record A)
    (a : ∀ i x n, least (seen edge t i x n) (c.found i x n))
    (b : ∀ i x, least (bad edge c.found i x) (c.blocked i x)) (i : ℕ) (x : A) :
    c.yes i x ↔ ∀ y, r y x → ∃ j, tick j i ∧ t j y := by
  rw [Record.yes,none_iff (b i x)]
  constructor
  · intro h y p
    obtain ⟨n,v⟩ := (spec x y).mp p
    have w : c.found i x n ≠ none := fun e => h n ⟨by simp [v],e⟩
    rw [ne_eq,none_iff (a i x n)] at w
    simpa only [seen,v,not_forall,not_not] using w
  rintro h n ⟨v,z⟩
  obtain ⟨y,e⟩ := Option.ne_none_iff_exists'.mp v
  obtain ⟨j,k,u⟩ := h y ((spec x y).mpr ⟨n,e⟩)
  exact ((none_iff (a i x n)).mp z j) ⟨k,by rw [e];exact u⟩

theorem reads {c : Record A} (h : checks edge c) : c.yes = cleared r :=
  (certified _ _).mp (resolve edge r spec _ c h.1 h.2)

theorem unique_record : ∃! c : Record A, checks edge c := by
  let f (i : ℕ) (x : A) (n : ℕ) := (least_unique (seen edge (cleared r) i x n)).exists.choose
  let g (i : ℕ) (x : A) := (least_unique (bad edge f i x)).exists.choose
  let c : Record A := ⟨g,f⟩
  have a (i x n) : least (seen edge (cleared r) i x n) (c.found i x n) :=
    (least_unique _).exists.choose_spec
  have b (i x) : least (bad edge c.found i x) (c.blocked i x) :=
    (least_unique _).exists.choose_spec
  have e : c.yes = cleared r := by
    funext i x
    exact propext ((resolve edge r spec _ c a b i x).trans (row r i x).symm)
  refine ⟨c,⟨by rw [e];exact a,b⟩,?_⟩
  intro d t
  have z := t.1
  rw [reads edge r spec t] at z
  have v : d.found = c.found := by
    funext i x n
    exact (least_unique _).unique (z i x n) (a i x n)
  have l := t.2
  rw [v] at l
  have u : d.blocked = c.blocked := by
    funext i x
    exact (least_unique _).unique (l i x) (b i x)
  exact congrArg₂ Record.mk u v

omit spec

def graphEdge (X : Diagram) (n : ℕ) := if X = [] then none else some (op X n)

theorem graph_spec (X Y : Diagram) : Child Y X ↔ ∃ n, graphEdge X n = some Y := by
  by_cases h : X = []
  · simp [Child,graphEdge,h]
  simp only [Child,ne_eq,graphEdge,h,if_false,not_false_eq_true,true_and,Option.some.injEq]
  exact exists_congr (fun _ => eq_comm)

open R4Forest.Histories (value)

def forestEdge (x n : ℕ) := match value n, value x with
  | some y, some z => if y < z then some n else none
  | _, _ => none

theorem forest_step (x n y : ℕ) : forestEdge x n = some y ↔
    n = y ∧ R5AdmissibleDomain.prior n x := by
  unfold forestEdge
  cases a : value n with
  | none => simp [R5AdmissibleDomain.prior,weak,a]
  | some u => cases b : value x with
    | none => simp [R5AdmissibleDomain.prior,weak,b]
    | some v =>
      rw [prior_iff a b]
      by_cases t : u < v <;> simp [t]

theorem forest_spec (x y : ℕ) : R5AdmissibleDomain.prior y x ↔ ∃ n, forestEdge x n = some y := by
  simp [forest_step]

theorem both : (∃! c : Record Diagram, checks graphEdge c) ∧
    (∃! c : Record ℕ, checks forestEdge c) :=
  ⟨unique_record graphEdge Child graph_spec,
    unique_record forestEdge R5AdmissibleDomain.prior forest_spec⟩

theorem read_both {d : Record Diagram} {f : Record ℕ}
    (g : checks graphEdge d) (b : checks forestEdge f) : d.yes = gone ∧ f.yes = past :=
  ⟨reads graphEdge Child graph_spec g,reads forestEdge R5AdmissibleDomain.prior forest_spec b⟩


/-- 普通端只查各个零步历史，不必为正答复再附一个时钟见证。 -/
theorem seeds (i : ℕ) : blank i ↔ ∀ m, past i (zeroStep m) := by
  have a (m) : past i (zeroStep m) ↔ level m ≤ time i :=
    forest i (x := seedAt m) (zeroStep_value m)
  rw [blank_iff]
  constructor
  · exact fun h m => (a m).mpr ((below m).le.trans h)
  intro h
  exact le_of_not_gt fun l => by
    obtain ⟨m,t⟩ := crosses l
    exact t.not_ge ((a m).mp (h m))

structure Certificate where
  diagrams : Record Diagram
  forests : Record ℕ
  counter : ℕ → Option ℕ
  index : ℕ

def valid (c : Certificate) :=
  checks graphEdge c.diagrams ∧ checks forestEdge c.forests ∧
  (∀ i, least (fun m => ¬c.forests.yes i (zeroStep m)) (c.counter i)) ∧
  c.counter c.index = none ∧ ∀ j, tick j c.index → c.counter j ≠ none

theorem extract {c : Certificate} (h : valid c) : c.index = cutCode := by
  have e (i) : c.counter i = none ↔ blank i := by
    rw [none_iff (h.2.2.1 i),seeds,←(read_both h.1 h.2.1).2]
    simp only [not_not]
  apply first_unique.unique _ (Classical.choose_spec first_unique.exists)
  exact ⟨(e _).mp h.2.2.2.1,fun j t l => h.2.2.2.2 j t ((e j).mpr l)⟩

theorem certificate : ∃! c : Certificate, valid c := by
  obtain ⟨d,p,_⟩ := both.1
  obtain ⟨f,q,_⟩ := both.2
  let g (i : ℕ) := (least_unique (fun m => ¬f.yes i (zeroStep m))).exists.choose
  have a (i) : least (fun m => ¬f.yes i (zeroStep m)) (g i) := (least_unique _).exists.choose_spec
  have e (i) : g i = none ↔ blank i := by
    rw [none_iff (a i),seeds,←(read_both p q).2]
    simp only [not_not]
  have t : first cutCode := Classical.choose_spec first_unique.exists
  refine ⟨⟨d,f,g,cutCode⟩,⟨p,q,a,(e _).mpr t.1,fun j h l => t.2 _ h ((e j).mp l)⟩,?_⟩
  intro c h
  have u := both.1.unique h.1 p
  have v := both.2.unique h.2.1 q
  have l := h.2.2.1
  rw [v] at l
  have w : c.counter = g := by
    funext i
    exact (least_unique _).unique (l i) (a i)
  have z := extract h
  cases c
  simp only [Certificate.mk.injEq] at *
  exact ⟨u,v,w,z⟩

/-- 查同一份通过核验的证书，直接读任一实际图的比较。 -/
theorem check_bit {c : Certificate} (h : valid c) {X : Diagram} (p : Path D X) :
    (c.diagrams.blocked c.index X ≠ none ↔ total < R X) ∧
    (c.diagrams.blocked topCode X ≠ none ↔ sizeS < R X) := by
  change (¬c.diagrams.yes c.index X ↔ _) ∧ (¬c.diagrams.yes topCode X ↔ _)
  rw [(read_both h.1 h.2.1).1,extract h,live (sound030.ofPath p),live (sound030.ofPath p),
    cut_time,top_time]
  exact ⟨Iff.rfl,Iff.rfl⟩

end R5TriDepth
