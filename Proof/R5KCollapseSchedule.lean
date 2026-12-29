import R5KCollapseIssue

/-! A countable fair schedule of finite requests based at earlier stages. -/
set_option autoImplicit false
namespace R5KCollapse
open QB QB.History QB.History.Phys Price
variable {G H : Stage} {z w : Site} {a b c j i n t x : ℕ} {p q : Price}

private def encodeRow (r : Row ℕ) : Option ℕ × Option (ℕ ⊕ ℕ) := (r.first,match r.second with
  | .pos i => some (.inl i)
  | .star => none
  | .label i => some (.inr i))

instance : Countable Price := by
  have inj : Function.Injective encodeRow := by
    rintro ⟨a,v⟩ ⟨b,w⟩ h
    cases v <;> cases w <;> simp_all [encodeRow]
  exact (show Function.Injective fun p : Price => p.word.map encodeRow from
    fun _ _ e => Price.ext (List.map_injective_iff.mpr inj e)).countable

instance : Countable Job := by
  refine Function.Injective.countable (f := fun J : Job => (J.c,J.u,J.β,J.req)) ?_
  rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ e
  simpa using e

noncomputable section
namespace FairRun

private theorem enum_exists : ∃ f : ℕ → ℕ × Job, Function.Surjective f := by
  letI : Nonempty Job := ⟨⟨0,0,low,[]⟩⟩
  exact exists_surjective_nat _

def task (t : ℕ) := enum_exists.choose t.unpair.1

theorem often (s : ℕ) (J : Job) (u : ℕ) : ∃ t, s ≤ t ∧ u ≤ t ∧ task t = (s,J) := by
  obtain ⟨x,e⟩ := enum_exists.choose_spec (s,J)
  have h := Nat.right_le_pair x (max s u)
  exact ⟨_,(le_max_left ..).trans h,(le_max_right ..).trans h,by simp [task,e]⟩

structure State (n : ℕ) where
  graph : Stage
  a : ℕ
  b : ℕ
  reserve : graph.reg a b (Price.top (n+1))
  history : ℕ → Site

def initial (n : ℕ) : State n where
  graph := {
    width := 2
    reg := fun i j p => i = 0 ∧ j = 1 ∧ p = Price.top (n+1)
    valid := by rintro _ _ _ ⟨rfl,rfl,rfl⟩; exact ⟨by decide,by decide,top_fits _ _⟩ }
  a := 0
  b := 1
  reserve := ⟨rfl,rfl,rfl⟩
  history := fun _ => unitSite

variable (S : State n)

def fallback : Job := ⟨S.a,S.b,Price.top (n+1),[]⟩

theorem fallback_ok : (fallback S).Valid S.graph :=
  ⟨mark_top n,⟨top_fits _ _,_,S.reserve,le_rfl⟩,by simp [fallback]⟩

def want (t : ℕ) := (task t).2.map (S.history (task t).1)

open Classical in
def chosen (t : ℕ) : Job := if (want S t).Valid S.graph then want S t else fallback S

theorem eligible (t : ℕ) : (chosen S t).Valid S.graph := by
  unfold chosen; split
  · assumption
  exact fallback_ok S

def advance (t : ℕ) : State n where
  graph := Job.issue (eligible S t)
  a := (chosen S t).old S.a
  b := (chosen S t).old S.b
  reserve := by
    have e := Job.Issued.right (J := chosen S t) S.reserve
    rw [tag_top] at e; exact e
  history := fun s => if s ≤ t then compose (chosen S t).old (S.history s) else unitSite

def run (n : ℕ) : ℕ → State n :=
  Nat.rec (motive := fun _ => State n) (initial n) fun t S => advance S t

def route (n : ℕ) : Route n where
  graph := fun t => (run n t).graph
  start := ⟨rfl,fun e => e.2.2.le⟩
  step := fun t => Job.turn (eligible (run n t) t)

theorem full (n t : ℕ) : Full ((route n).step t) := Job.full (eligible (run n t) t)

end FairRun
end
end R5KCollapse
