import R5KLowerPriceShape
import R5KLowerRestartTogether

/-! A nonconstant price from a genuine two-cut history. The second cut
uses the label 0 and retains h₂ in the unused suffix. -/
set_option autoImplicit false
namespace R5KLowerRestart.FairRun
open BTBMS Route Inner Price
noncomputable section

def labelWord : Inner.Word := [[],[(0,5)],[(1,1),(0,5)]]

theorem example_history : History 1 labelWord := by
  have h : History 1 [[],[(0,5)],[(1,5)]] := by
    exact History.cut (W := [[]]) (P := []) (c := 0) (a := 6) (B := []) (b := 5) (n := 2)
      History.start (by decide) (by decide) (by simp) (by decide)
  have cut := History.cut (W := [[],[(0,5)]]) (P := []) (c := 1) (a := 5) (B := []) (b := 1)
    (n := 1) h (by decide) (by decide) (by simp) (by decide)
  simpa [labelWord,blocks,scan,push,QB.shift,List.range_succ] using cut

theorem label_scope : Scoped 1 (Inner.print 1 labelWord) := by
  intro f g h
  have plain (n : ℕ) : f (true,n) = g (true,n) := h _ (by simp)
  have named : f (false,0) = g (false,0) := h _ (fun _ => by decide)
  simp [Inner.print,letter,labelWord,Tree.map,Tree.mapCols,Tree.mapCol,Tree.empty,
    List.replicate_succ,plain,named]

def ticket : Price := ⟨_,1,.history example_history label_scope (by decide +kernel)⟩

theorem ticket_paid : Paid (route.graph 0) 0 1 ticket :=
  ⟨.history example_history label_scope (by decide +kernel),Price.top,⟨rfl,rfl,rfl⟩,
    by change ticket.key ≤ Price.top.key; decide +kernel,
    by change Price.mark.key < ticket.key; decide +kernel⟩

def variableFee (x : X) : Cost X := fun u => rename (fun _ => u x) ticket.key

theorem varies {x y : X} (h : x ≠ y) : variableFee x ≠ variableFee y := by
  intro e
  have l := congrFun e (fun z => if z = x then 0 else 1)
  simp only [variableFee,if_neg h.symm] at l
  exact (show rename (fun _ => 0) ticket.key ≠ rename (fun _ => 1) ticket.key by decide +kernel) l

theorem tag_edge : route.Edge a b (variableFee a) := by
  refine ⟨0,0,1,ticket,ticket_paid,rfl,one.symm,?_⟩
  funext u
  apply label_scope.eq
  intro i l
  rw [show i = 0 by omega]; rfl

theorem tag_lt : route.Cheaper (variableFee a) (fun _ => R5KLowerGap.top) := by
  refine ⟨0,?_⟩
  intro t _
  change rename _ ticket.key < _
  generalize route.pos a t = x
  change Tree.cmp keyLabelCmp _ _ = .lt
  rfl

/-- One placement reflects both the initial label and any fixed J. -/
theorem fresh (n : ℕ) : ∃ x, x < a ∧ route.Edge x a (variableFee x) ∧
    variableFee x ≠ variableFee a ∧ graph.edge (R5KLowerGap.J n) x a := by
  let j : Cost X := fun _ => R5KLowerGap.J n
  have e : route.Edge a b (fun _ => R5KLowerGap.top) := graph.initial
  have m : route.Edge a b j := weaken e (rung_fits n 0) (R5KLowerGap.between n).1
    (R5KLowerGap.between n).2.le
  have t : route.Cheaper j (fun _ => R5KLowerGap.top) := ⟨0,fun _ _ => (R5KLowerGap.between n).2⟩
  obtain ⟨f,r⟩ := batch fair e [a] (by simpa using before) [] (by simp)
    [(a,variableFee a),(a,j)] (by simp only [List.forall_mem_cons]; exact ⟨⟨tag_edge,tag_lt⟩,
      ⟨m,t⟩,by simp⟩)
  have l := r.below a List.mem_cons_self
  exact ⟨_,l,r.terminal _ List.mem_cons_self,varies l.ne,
    r.terminal _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

def inside (x : X) (n : ℕ) : List route.Triple :=
  [(x,a,variableFee x),(x,a,fun _ => R5KLowerGap.J n)]

def asked (n : ℕ) : List route.Pair :=
  [(a,variableFee a),(a,fun _ => R5KLowerGap.J n)]

def ledger (x : X) (n : ℕ) (f : X → X) : List route.Triple :=
  (a,b,fun _ => R5KLowerGap.top) :: (inside x n ++
    ((asked n).map fun e => (e.1,b,e.2)) ++ route.reflected a f (inside x n) (asked n))

/-- A mixed two-point reflection with a fixed old point x, a genuinely
moved label a, and eight simultaneous internal/terminal requirements. -/
theorem two [Lower] (n : ℕ) : ∃ (x : X) (f : X → X),
    f x = x ∧ x < f a ∧ f a < a ∧ variableFee (f a) ≠ variableFee a ∧
    route.Edge x (f a) (variableFee x) ∧ route.Edge (f a) a (variableFee (f a)) ∧
    graph.edge (R5KLowerGap.J n) x (f a) ∧ graph.edge (R5KLowerGap.J n) (f a) a ∧
    ∃ t₀, ∀ t ≥ t₀, ∃ F, QB.History.Phys.NonemptyReach R5KLowerGap.star F ∧
      IsStd F ∧ route.active t x F ∧ route.Display t F (ledger x n f) := by
  obtain ⟨x,l,h,_,k⟩ := fresh n
  have e : route.Edge a b (fun _ => R5KLowerGap.top) := graph.initial
  have m := weaken e (rung_fits n 0) (R5KLowerGap.between n).1 (R5KLowerGap.between n).2.le
  have t : route.Cheaper (fun _ => R5KLowerGap.J n) (fun _ => R5KLowerGap.top) :=
    ⟨0,fun _ _ => (R5KLowerGap.between n).2⟩
  obtain ⟨f,r,w⟩ := batch_switch fair route.restart.root R5KLowerGap.starStd (l.trans before)
    e [x,a] (by simp [before,l.trans before]) (inside x n)
    (by simp only [inside,List.forall_mem_cons]; exact ⟨⟨h,before⟩,⟨k,before⟩,by simp⟩)
    (asked n) (by simp only [asked,List.forall_mem_cons]; exact ⟨⟨tag_edge,tag_lt⟩,⟨m,t⟩,by simp⟩)
  have fixed := r.fixed x List.mem_cons_self l
  have bound := r.below a (by simp)
  have mono := r.mono x List.mem_cons_self a (by simp) l
  have i : route.Edge (f x) (f a) (variableFee (f x)) := r.edges _ List.mem_cons_self
  have j : graph.edge (R5KLowerGap.J n) (f x) (f a) :=
    r.edges _ (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [fixed] at mono i j
  exact ⟨x,f,fixed,mono,bound,varies bound.ne,i,r.terminal _ List.mem_cons_self,j,
    r.terminal _ (List.mem_cons_of_mem _ List.mem_cons_self),w⟩

#print axioms fresh
#print axioms two
end
end R5KLowerRestart.FairRun
