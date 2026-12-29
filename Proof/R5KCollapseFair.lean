import R5KCollapseSchedule

/-! Finitely many registrations at each stage. Every legal finite request
is actually executed, even if the controlling edge has moved many times. -/
set_option autoImplicit false
namespace R5KCollapse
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
variable (P : Route n)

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
  obtain ⟨u,q,h,v⟩ := e
  exact ⟨site_fits _ u,_,carry_reg f l h,(tag_lt _).monotone v⟩

theorem carry_job (f : ∀ t, Full (P.step t)) (l : s ≤ t) {J : Job} (e : J.Valid (P.graph s)) :
    (J.map (P.carry s t)).Valid (P.graph t) := by
  have m := (tag_lt (P.carry s t)) e.above
  rw [mark,tag_top] at m
  refine ⟨m,carry_paid f l e.control,?_⟩
  intro v hv
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
  exact ⟨carry_paid f l (e.legal w hw).1,tag_lt _ (e.legal w hw).2⟩

end Route

namespace FairRun

theorem finite (n t : ℕ) : FiniteGraph ((route n).graph t) := by
  induction t with
  | zero =>
    apply (Set.finite_singleton (0,1,Price.top (n+1))).subset
    rintro ⟨i,k,p⟩ ⟨rfl,rfl,rfl⟩; exact rfl
  | succ t ih => exact issued_finite (eligible (run n t) t) ih

theorem history (n t s : ℕ) : (run n t).history s = (route n).carry s t := by
  ext i
  change (run n t).history s i = (route n).followAt s t i
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Route.follow_eq]
    change (if s ≤ t then compose (chosen (run n t) t).old ((run n t).history s) else unitSite) i = _
    split
    · rw [Function.comp_apply,← ih]; rfl
    rfl

theorem fair (n : ℕ) : (route n).Fair := by
  refine ⟨finite n,full n,?_⟩
  intro s J h u
  obtain ⟨t,le,b,e⟩ := often s J u
  refine ⟨t,le,b,?_⟩
  have k : want (run n t) t = J.map ((route n).carry s t) := by rw [want,e,history]
  change chosen (run n t) t = _
  unfold chosen; rw [k,if_pos (show Job.Valid (run n t).graph _ from Route.carry_job (full n) le h)]

end FairRun
end R5KCollapse
