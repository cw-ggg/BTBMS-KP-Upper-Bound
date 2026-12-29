import R5KLowerRestartFair

/- Outer construction adapted from ../collapse to literal dynamic keys. -/
/-! Finite graph reflection read on actual permanent names. -/
set_option autoImplicit false
namespace R5KLowerRestart.Route
open QB QB.History QB.History.Phys Price
noncomputable section
variable {n a b s t : ℕ} (P : Route) {p : Price}

open Classical in
def node (s i : ℕ) : P.Name :=
  if h : i < (P.graph s).width then (P.slot s h).choose else P.last

theorem node_spec (h : a < (P.graph s).width) :
    (P.node s a).born ≤ s ∧ P.pos (P.node s a) s = a := by
  rw [node,dif_pos h]; exact (P.slot _ h).choose_spec

theorem node_strict (h : a < b) (l : b < (P.graph s).width) : P.node s a < P.node s b := by
  obtain ⟨u,x⟩ := P.node_spec (h.trans l)
  obtain ⟨v,y⟩ := P.node_spec l
  rw [lt_at u v,x,y]; exact h

theorem forward (k : s ≤ t) (l : a < (P.graph s).width) :
    P.node t (P.carry s t a) = P.node s a := by
  obtain ⟨u,x⟩ := P.node_spec l
  obtain ⟨v,y⟩ := P.node_spec (P.follow_width k l)
  apply uniq v (u.trans k)
  rw [y]
  clear y v
  induction t, k using Nat.le_induction with
  | base => rw [P.follow_zero le_rfl,x]; rfl
  | succ t le ih => rw [P.follow_next le,next (u.trans le),ih]

theorem node_step (l : a < (P.graph t).width) :
    P.node (t+1) ((P.step t).old a) = P.node t a := by
  have h := P.forward (Nat.le_succ t) l
  rw [P.carry_next le_rfl,P.carry_start] at h
  exact h

abbrev Cost (X : Type) := (X → ℕ) → BTBMS.Key

def roll {X : Type} (f : ℕ → X) (p : Price) : Cost X :=
  fun u => rename (u ∘ f) p.key

def act {X Y : Type} (f : X → Y) (q : Cost X) : Cost Y := fun u => q (u ∘ f)

def Edge (a b : P.Name) (q : Cost P.Name) : Prop :=
  ∃ s i j p, Paid (P.graph s) i j p ∧ a = P.node s i ∧ b = P.node s j ∧
    q = roll (P.node s) p

theorem retag (z : Site) (p : Price) :
    roll (P.node s) (tag z p) = roll (P.node s ∘ z) p := by
  funext u; exact twice z (u ∘ P.node s) p.key

structure Reflection (s : ℕ) (J : Job) (f : ℕ → P.Name) : Prop where
  mono : ∀ {i j}, i < j → j < J.u → f i < f j
  below : ∀ i, i < J.u → f i < P.node s J.c
  fixed : ∀ i, i < J.c → f i = P.node s i
  left : ∀ i, i < J.u → f i ≤ P.node s i
  internal : ∀ {i j q}, Paid (P.graph s) i j q → j < J.u →
    P.Edge (f i) (f j) (roll f q)
  endpoints : ∀ {i q}, (i,q) ∈ J.req →
    P.Edge (f i) (P.node s J.c) (roll f q)

theorem reflect (h : P.Fair) {J : Job} (v : J.Valid (P.graph s)) :
    ∃ f, P.Reflection s J f := by
  obtain ⟨t,le,_,e⟩ := h.serve v s
  let r := P.step t
  let z := P.carry s t
  let f := P.node (t+1) ∘ z
  have ec : r.c = z J.c := congrArg Job.c e
  have eu : r.u = z J.u := congrArg Job.u e
  have fw {i} (l : i ≤ J.u) : P.node (t+1) (r.old (z i)) = P.node s i :=
    (P.node_step (P.follow_width le (l.trans_lt v.control.bounds.2))).trans
      (P.forward le (l.trans_lt v.control.bounds.2))
  have cut : P.node (t+1) r.u = P.node s J.c := by
    have a := fw v.control.bounds.1.le
    rw [← ec,r.at_cut] at a; exact a
  have endLt : r.u < (P.graph (t+1)).width := by rw [← r.at_cut]; exact r.range (r.lt.trans r.bound)
  have early {i} (l : i < J.u) : z i < r.u := by rw [eu]; exact z.strictMono l
  refine ⟨f,⟨fun l k => P.node_strict (z.strictMono l) ((early k).trans endLt),?_,?_,?_,?_,?_⟩⟩
  · intro i l
    rw [← cut]; exact P.node_strict (early l) endLt
  · intro i l
    have a := fw (l.trans v.control.bounds.1).le
    have b : z i < r.c := by rw [ec]; exact z.strictMono l
    rw [Turn.old,shift,if_neg b.not_ge] at a; exact a
  · intro i l
    rw [← fw l.le]
    have bound := r.range ((early l).trans r.bound)
    have g : z i ≤ r.old (z i) := by unfold Turn.old shift; split <;> omega
    rcases g.lt_or_eq with m|m
    · exact (P.node_strict m bound).le
    exact (congrArg (P.node (t+1)) m).le
  · intro i j q a l
    obtain ⟨fit,p,g,w,m⟩ := carry_paid h.full le a
    exact ⟨t+1,z i,z j,tag z q,⟨fit,p,(h.full t).left g (early l),w,m⟩,
      rfl,rfl,(P.retag z q).symm⟩
  · intro i q a
    have req : (z i,tag z q) ∈ r.requests := by
      change (z i,tag z q) ∈ (P.step t).job.req
      rw [e]; exact List.mem_map.mpr ⟨_,a,rfl⟩
    exact ⟨t+1,z i,r.u,tag z q,⟨(r.legal _ req).1.1,_,(h.full t).ends req,le_rfl,by obtain ⟨_,_,_,_,m⟩ := (r.legal _ req).1; exact m⟩,
      rfl,cut.symm,(P.retag z q).symm⟩

end
end R5KLowerRestart.Route

namespace R5KLowerRestart.Route
open Price
variable {i j s t : ℕ} {P : Route} {a b : P.Name} {q : Cost P.Name} {p : Price}

theorem node_pos (ha : a.born ≤ t) : P.node t (P.pos a t) = a :=
  uniq (P.node_spec (width ha)).1 ha (P.node_spec (width ha)).2

def At (P : Route) (t : ℕ) (a b : P.Name) (q : Cost P.Name) :=
  a.born ≤ t ∧ b.born ≤ t ∧ ∃ p, Paid (P.graph t) (P.pos a t) (P.pos b t) p ∧
    q = roll (P.node t) p

theorem Edge.eventually (e : P.Edge a b q) (h : P.Fair) :
    ∃ s, ∀ t ≥ s, P.At t a b q := by
  obtain ⟨s,i,j,r,w,rfl,rfl,rfl⟩ := e
  obtain ⟨hi,hj⟩ := w.bounds
  refine ⟨s,?_⟩
  intro t l
  have x := P.forward l (hi.trans hj)
  have y := P.forward l hj
  refine ⟨(P.node_spec (hi.trans hj)).1.trans l,(P.node_spec hj).1.trans l,
    tag (P.carry s t) r,?_,?_⟩
  · rw [← x,← y,(P.node_spec (a := P.carry s t i) (P.follow_width l (hi.trans hj))).2,
      (P.node_spec (a := P.carry s t j) (P.follow_width l hj)).2]
    exact carry_paid h.full l w
  · rw [P.retag]
    funext z
    apply (Certificate.scope w.1).eq
    intro u v
    exact congrArg z (P.forward l (v.trans_le (hi.trans hj))).symm


/-- At well-supported stages, evaluation returns exactly the legal stage key. -/
theorem inverse (h : Paid (P.graph t) i j p) (e : q = roll (P.node t) p) (f : ℕ → ℕ) :
    q (fun x => f (P.pos x t)) = rename f p.key := by
  rw [e]
  apply (Certificate.scope h.1).eq
  intro u v
  exact congrArg f (P.node_spec (v.trans_le (h.bounds.1.trans h.bounds.2))).2

theorem eval (h : Paid (P.graph t) i j p) (e : q = roll (P.node t) p) :
    q (fun x => P.pos x t) = p.key := (inverse h e id).trans (unit _)

def Cheaper (P : Route) (q β : Cost P.Name) :=
  ∃ s, ∀ t ≥ s, q (fun x => P.pos x t) < β (fun x => P.pos x t)

variable {X : Type}
theorem eventually_all {R : X → ℕ → Prop} (L : List X)
    (g : ∀ x ∈ L, ∃ s, ∀ t ≥ s, R x t) : ∃ s, ∀ t ≥ s, ∀ x ∈ L, R x t := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons x L ih =>
    obtain ⟨a,h⟩ := g _ List.mem_cons_self
    obtain ⟨b,k⟩ := ih fun y hy => g _ (List.mem_cons_of_mem _ hy)
    exact ⟨max a b,fun t l => List.forall_mem_cons.mpr
      ⟨h t ((le_max_left ..).trans l),k t ((le_max_right ..).trans l)⟩⟩

end R5KLowerRestart.Route
