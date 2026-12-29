import R5KLowerRestartSimulation

/- Outer construction adapted from ../collapse to literal dynamic keys. -/
/-! All three kinds of registration, with independent legality checks
for the requested and witnessing prices. -/
set_option autoImplicit false
namespace R5KLowerRestart
open QB QB.History QB.History.Phys Price
variable {G H : Stage} {z w : Site} {a b c j i n t x : ℕ} {p q : Price}

def unitSite : Site := ⟨⟨id,Function.injective_id⟩,Iff.rfl⟩

def compose (z w : Site) : Site := ⟨⟨z ∘ w,z.injective.comp w.injective⟩,by
  intro a b; exact z.le_iff_le.trans w.le_iff_le⟩

theorem tag_unit (p : Price) : tag unitSite p = p := Price.ext (unit _)

theorem tag_compose (z w : Site) (p : Price) : tag (compose z w) p = tag z (tag w p) :=
  Price.ext (twice w z p.key).symm

theorem site_fits (z : Site) (h : FitsAt (a+1) p) : FitsAt (z a+1) (tag z p) :=
  tag_fits h (Nat.lt_succ_self _)

@[ext] structure Job where
  c : ℕ
  u : ℕ
  β : Price
  req : Line

structure Job.Valid (G : Stage) (J : Job) : Prop where
  above : mark < J.β
  control : Paid G J.c J.u J.β
  legal : ∀ e ∈ J.req, Paid G e.1 J.u e.2 ∧ e.2 < J.β

def Job.map (J : Job) (z : Site) : Job :=
  ⟨z J.c,z J.u,tag z J.β,J.req.map fun e => (z e.1,tag z e.2)⟩

def Job.old (J : Job) : Site :=
  let f := shift J.c (J.u-J.c)
  have h : StrictMono f := fun _ _ => shift_strict _ _ _ _
  ⟨⟨f,h.injective⟩,h.le_iff_le⟩

def Turn.job (r : Turn G H) : Job := ⟨r.c,r.u,r.β,r.requests⟩

structure Full (r : Turn G H) : Prop where
  right : ∀ {a b q}, G.reg a b q → H.reg (r.old a) (r.old b) (tag r.job.old q)
  left : ∀ {a b q}, G.reg a b q → b < r.u → H.reg a b q
  ends : ∀ {a q}, (a,q) ∈ r.requests → H.reg a r.u q

namespace Job
variable {J : Job}

inductive Issued (G : Stage) (J : Job) : ℕ → ℕ → Price → Prop where
  | right {a b : ℕ} {p : Price} : G.reg a b p → Issued G J (J.old a) (J.old b) (tag J.old p)
  | left {a b : ℕ} {p : Price} : G.reg a b p → b < J.u → Issued G J a b p
  | ends {a : ℕ} {p : Price} : (a,p) ∈ J.req → Issued G J a J.u p

def issue (h : Valid G J) : Stage where
  width := G.width + (J.u - J.c)
  reg := Issued G J
  valid := by
    intro a b q v
    cases v with
    | @right x y p e =>
      obtain ⟨u,w,k⟩ := G.valid e
      refine ⟨J.old.strictMono u,?_,site_fits _ k⟩
      change shift J.c (J.u-J.c) y < _
      unfold shift; split <;> omega
    | left e _ =>
      obtain ⟨u,w,k⟩ := G.valid e
      exact ⟨u,by omega,k⟩
    | ends e =>
      have v := (h.legal _ e).1
      exact ⟨v.bounds.1,v.bounds.2.trans_le (Nat.le_add_right _ _),v.1⟩

def turn (h : Valid G J) : Turn G (issue h) where
  c := J.c
  u := J.u
  β := J.β
  above := h.above
  control := h.control
  requests := J.req
  legal := h.legal
  width := rfl
  source := by
    intro a b q v
    cases v with
    | right e => exact .inl ⟨_,_,_,e,rfl,rfl,le_rfl⟩
    | left e l => exact .inr (.inl ⟨_,e,l,le_rfl⟩)
    | ends e => exact .inr (.inr ⟨_,e,rfl,le_rfl⟩)

theorem full (h : Valid G J) : Full (turn h) :=
  ⟨fun e => Issued.right e,fun e l => Issued.left e l,fun e => Issued.ends e⟩

end Job
end R5KLowerRestart
/-! A countable fair schedule of finite requests based at earlier stages. -/
set_option autoImplicit false
namespace R5KLowerRestart
open QB QB.History QB.History.Phys Price
variable {G H : Stage} {z w : Site} {a b c j i n t x : ℕ} {p q : Price}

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

structure State where
  graph : Stage
  a : ℕ
  b : ℕ
  reserve : graph.reg a b (Price.top)
  history : ℕ → Site

def initial : State where
  graph := {
    width := 2
    reg := fun i j p => i = 0 ∧ j = 1 ∧ p = Price.top
    valid := by rintro _ _ _ ⟨rfl,rfl,rfl⟩; exact ⟨by decide,by decide,top_fits _⟩ }
  a := 0
  b := 1
  reserve := ⟨rfl,rfl,rfl⟩
  history := fun _ => unitSite

variable (S : State)

def fallback : Job := ⟨S.a,S.b,Price.top,[]⟩

theorem fallback_ok : (fallback S).Valid S.graph :=
  ⟨mark_top,⟨top_fits _,_,S.reserve,le_rfl,mark_top⟩,by simp [fallback]⟩

def want (t : ℕ) := (task t).2.map (S.history (task t).1)

open Classical in
def chosen (t : ℕ) : Job := if (want S t).Valid S.graph then want S t else fallback S

theorem eligible (t : ℕ) : (chosen S t).Valid S.graph := by
  unfold chosen; split
  · assumption
  exact fallback_ok S

def advance (t : ℕ) : State where
  graph := Job.issue (eligible S t)
  a := (chosen S t).old S.a
  b := (chosen S t).old S.b
  reserve := by
    have e := Job.Issued.right (J := chosen S t) S.reserve
    rw [tag_top] at e; exact e
  history := fun s => if s ≤ t then compose (chosen S t).old (S.history s) else unitSite

def run : ℕ → State :=
  Nat.rec (motive := fun _ => State) initial fun t S => advance S t

def route : Route where
  graph := fun t => (run t).graph
  start := ⟨rfl,fun e => e.2.2.le⟩
  step := fun t => Job.turn (eligible (run t) t)

theorem full (t : ℕ) : Full (route.step t) := Job.full (eligible (run t) t)

end FairRun
end
end R5KLowerRestart
/-! Finitely many registrations at each stage. Every legal finite request
is actually executed, even if the controlling edge has moved many times. -/
set_option autoImplicit false
namespace R5KLowerRestart
open QB QB.History QB.History.Phys Price
variable {G H : Stage} {z w : Site} {a b c j i n t s : ℕ} {p q : Price}

def FiniteGraph (G : Stage) := Set.Finite {v : ℕ × ℕ × Price | G.reg v.1 v.2.1 v.2.2}

theorem issued_finite {J : Job} (h : J.Valid G) (f : FiniteGraph G) : FiniteGraph (Job.issue h) := by
  have e := Set.Finite.image (fun v : ℕ × ℕ × Price =>
    (J.old v.1,J.old v.2.1,tag J.old v.2.2)) f
  have k := (J.req.finite_toSet).image fun v => (v.1,J.u,v.2)
  apply ((e.union f).union k).subset
  rintro ⟨a,b,p⟩ r
  change Job.Issued G J a b p at r
  cases r with
  | right l => exact .inl (.inl ⟨(_,_,_),l,rfl⟩)
  | left l _ => exact .inl (.inr l)
  | ends l => exact .inr ⟨(_,_),l,rfl⟩

namespace Route
variable (P : Route)

noncomputable def carry (s t : ℕ) : Site := ⟨⟨P.followAt s t,(P.follow_mono s t).injective⟩,
  (P.follow_mono s t).le_iff_le⟩

theorem carry_start (s : ℕ) : P.carry s s = unitSite := by
  ext i; change P.followAt s s i = i; rw [P.follow_zero le_rfl]; rfl

theorem carry_next (l : s ≤ t) : P.carry s (t+1) = compose (P.step t).job.old (P.carry s t) := by
  ext i; exact P.follow_next l

structure Fair : Prop where
  finite : ∀ t, FiniteGraph (P.graph t)
  full : ∀ t, Full (P.step t)
  serve : ∀ {s J}, Job.Valid (P.graph s) J → ∀ u,
    ∃ t, s ≤ t ∧ u ≤ t ∧ (P.step t).job = J.map (P.carry s t)

variable {P}

theorem carry_reg (f : ∀ t, Full (P.step t)) (l : s ≤ t) (e : (P.graph s).reg a b p) :
    (P.graph t).reg (P.carry s t a) (P.carry s t b) (tag (P.carry s t) p) := by
  induction t, l using Nat.le_induction with
  | base => rw [P.carry_start,tag_unit]; exact e
  | succ t le ih => rw [P.carry_next le,tag_compose]; exact (f t).right ih

theorem carry_paid (f : ∀ t, Full (P.step t)) (l : s ≤ t) (e : Paid (P.graph s) a b p) :
    Paid (P.graph t) (P.carry s t a) (P.carry s t b) (tag (P.carry s t) p) := by
  obtain ⟨u,q,h,v,w⟩ := e
  exact ⟨site_fits _ u,_,carry_reg f l h,(tag_lt _).monotone v,by simpa only [tag_mark] using tag_lt (P.carry s t) w⟩

theorem carry_job (f : ∀ t, Full (P.step t)) (l : s ≤ t) {J : Job} (e : J.Valid (P.graph s)) :
    (J.map (P.carry s t)).Valid (P.graph t) := by
  have m := (tag_lt (P.carry s t)) e.above
  rw [tag_mark] at m
  refine ⟨m,carry_paid f l e.control,?_⟩
  intro v hv
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
  exact ⟨carry_paid f l (e.legal w hw).1,tag_lt _ (e.legal w hw).2⟩

end Route

namespace FairRun

theorem finite (t : ℕ) : FiniteGraph (route.graph t) := by
  induction t with
  | zero =>
    apply (Set.finite_singleton (0,1,Price.top)).subset
    rintro ⟨i,k,p⟩ ⟨rfl,rfl,rfl⟩; exact rfl
  | succ t ih => exact issued_finite (eligible (run t) t) ih

theorem history (t s : ℕ) : (run t).history s = route.carry s t := by
  ext i
  change (run t).history s i = route.followAt s t i
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Route.follow_eq]
    change (if s ≤ t then compose (chosen (run t) t).old ((run t).history s) else unitSite) i = _
    split
    · rw [Function.comp_apply,← ih]; rfl
    rfl

theorem fair : route.Fair := by
  refine ⟨finite,full,?_⟩
  intro s J h u
  obtain ⟨t,le,b,e⟩ := often s J u
  refine ⟨t,le,b,?_⟩
  have k : want (run t) t = J.map (route.carry s t) := by rw [want,e,history]
  change chosen (run t) t = _
  unfold chosen; rw [k,if_pos (show Job.Valid (run t).graph _ from Route.carry_job full le h)]

end FairRun
end R5KLowerRestart
