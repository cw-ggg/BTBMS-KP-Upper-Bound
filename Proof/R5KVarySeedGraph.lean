import R5KVarySeedGrowth
set_option autoImplicit false
noncomputable section
namespace R5KVarySeed
open R5KLowerRestart R5KLowerRestart.FairRun R5KLowerGap BTBMS
open R5KLowerRestart.Route (Cost Edge act)
variable {i : ℕ} {f : ℕ → X} {p q : Key} {x y z : X}

/-- The entire ordered alphabet stays strictly to the left of the control. -/
structure Early (i : ℕ) (f : ℕ → X) (x : X) : Prop where
  inc : ∀ a b, a < b → b < i → f a < f b
  low : ∀ a, a < i → f a < x

def cost (f : ℕ → X) (p : Key) : Cost X := fun u => rename (u ∘ f) p

theorem cost_J (f : ℕ → X) (n : ℕ) : cost f (J n) = fun _ => J n :=
  Route.roll_const (P:=route) (Price.rung_fits n 0) f

theorem Early.cheap (h : Early i f x) (sp : Scoped i p) (sq : Scoped i q) (l : p < q) :
    route.Cheaper (cost f p) (cost f q) := by
  obtain ⟨s,b⟩ := Route.eventually_all (R := fun a t => (f a).born ≤ t) (List.range i)
    (fun a _ => ⟨(f a).born,fun _ l => l⟩)
  refine ⟨s,?_⟩
  intro t ht
  have born : ∀ a, a < i → (f a).born ≤ t := fun a ha => b _ ht a (List.mem_range.mpr ha)
  let g := (fun a : X => route.pos a t) ∘ f
  let r (a : ℕ) := if a < i then g a else g (i-1) + (a+1-i)
  have mono : StrictMono r := by
    apply strictMono_nat_of_lt_succ
    intro a
    by_cases u : a+1 < i
    · simp only [r,if_pos u,if_pos (show a < i by omega)]
      exact (Route.lt_at (born a (by omega)) (born _ u)).mp (h.inc _ _ (by omega) u)
    by_cases v : a < i
    · simp only [r,if_neg u,if_pos v,show i-1 = a by omega]; omega
    simp only [r,if_neg u,if_neg v]; omega
  have e : ∀ a, a < i → g a = r a := fun a ha => (if_pos ha).symm
  change rename g p < rename g q
  rw [sp.eq e,sq.eq e]
  exact strict mono l

theorem Early.legal (h : Early i f x) (cert : Certificate i p) (lo : J 0 ≤ p) :
    route.Legal x (cost f p) :=
  Route.legal_roll (p:=⟨p,i,cert⟩) f cert ((between 0).1.trans_le lo) h.inc
    (fun _ a => (h.low _ a).le)

/-- Any finite ordered alphabet is available below any positive rung. -/
theorem supply {n : ℕ} (e : graph.edge (J (n+1)) x y) (i : ℕ) : ∃ f, Early i f x := by
  induction i with
  | zero => exact ⟨fun _ => x,fun _ _ _ l => by omega,fun _ l => by omega⟩
  | succ i ih =>
    obtain ⟨f,h⟩ := ih
    let S := (Finset.range i).image f
    have low : ∀ a ∈ S, a < x := by
      intro a ha
      obtain ⟨k,m,rfl⟩ := Finset.mem_image.mp ha
      exact h.low k (Finset.mem_range.mp m)
    have lt : x < y := Route.Edge.lt (P:=route) (q:=fun _ => J (n+1)) e
    obtain ⟨z,zx,_,late,_⟩ := R5KFairLevels.place e lt (prices (Nat.lt_succ_self n))
      (R5KFairCompile.lower e (Nat.le_succ _)) S low ∅
    refine ⟨fun a => if a < i then f a else z,?_,?_⟩
    · intro a b ab bi
      rw [if_pos (show a < i by omega)]
      split
      next u => exact h.inc a b ab u
      exact late _ (Finset.mem_image.mpr ⟨a,Finset.mem_range.mpr (by omega),rfl⟩)
    intro a ha
    split
    next u => exact h.low a u
    exact zx

/-- Reflection preserves every support label, even those erased by a cut. -/
theorem fresh (h : Early i f x) (sq : Scoped i q) (e : route.Edge x y (cost f q))
    (cert : Certificate i p) (lo : J 0 ≤ p) (l : p < q) (zx : z < x) :
    ∃ u, z < u ∧ u < x ∧ Early i f u ∧ route.Edge u x (cost f p) := by
  have lt := h.cheap cert.scope sq l
  have pay := Route.Edge.lower fair e (h.legal cert lo) lt
  let S := (List.range i).map f
  let L := x :: z :: S
  have mem : ∀ a, a < i → f a ∈ L := fun a ha => List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a,List.mem_range.mpr ha,rfl⟩))
  have low : ∀ a ∈ L, a < y := by
    refine List.forall_mem_cons.mpr ⟨e.lt,List.forall_mem_cons.mpr ⟨zx.trans e.lt,?_⟩⟩
    intro a ha
    obtain ⟨k,m,rfl⟩ := List.mem_map.mp ha
    exact (h.low k (List.mem_range.mp m)).trans e.lt
  obtain ⟨g,r⟩ := Route.batch fair e L low [] (by simp) [(x,cost f p)]
    (by simp only [List.forall_mem_cons]; exact ⟨⟨pay,lt⟩,by simp⟩)
  have xm : x ∈ L := List.mem_cons_self
  have past : ∀ a ∈ L, a < x → a < g x := fun a ha l =>
    (r.fixed a ha l).symm.trans_lt (r.mono a ha x xm l)
  have eq : act g (cost f p) = cost f p := by
    funext v
    exact cert.scope.eq (f:=(v ∘ g) ∘ f) (g:=v ∘ f) fun a ha =>
      congrArg v (r.fixed _ (mem a ha) (h.low a ha))
  refine ⟨_,past _ (List.mem_cons_of_mem _ List.mem_cons_self) zx,r.below _ xm,
    ⟨h.inc,fun a ha => past _ (mem a ha) (h.low a ha)⟩,?_⟩
  rw [← eq]
  exact r.terminal _ List.mem_cons_self

#print axioms fresh
#print axioms supply
end R5KVarySeed
