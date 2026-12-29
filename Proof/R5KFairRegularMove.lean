import R5KFairFamiliesTrace
/-! All unused codes are isolated. Paid worlds always have infinitely many such codes. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairRegular
open R5KFairCompile hiding member
open Function R5KLogic R5KLowerGap R5KFairFamilies
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KLowerRestart.FairRun (X graph)

structure Columns where
  mem : Obj → Obj → Prop
  support : ∀ {x}, Acc mem x → x.2 = []

namespace Columns
variable (C : Columns)

def E (x y : Obj) := Acc C.mem y ∧ C.mem x y
def ambient : Relation Obj := fun _ => C.E
def B : Body := fun _ _ => C.E

/-- A closed subdomain is enough. The extra disjunct in the auxiliary relation
forces nonempty supports outside its accessible part. It never enters `B`. -/
def aux (R : Obj → Obj → Prop) (x y : Obj) := R x y ∨ x = y ∧ y.2 ≠ []

theorem aux_support {R : Obj → Obj → Prop} {x : Obj} (a : Acc (aux R) x) : x.2 = [] := by
  induction a with
  | intro x _ ih => exact Classical.byContradiction fun h => h (ih x (.inr ⟨rfl,h⟩))

def fromRelation (R : Obj → Obj → Prop) : Columns := ⟨aux R,aux_support⟩

theorem fromRelation_E {R : Obj → Obj → Prop}
    (down : ∀ x y, R x y → y.2 = [] → x.2 = []) (x y : Obj) :
    (fromRelation R).E x y ↔ Acc R y ∧ y.2 = [] ∧ R x y := by
  have sub {u : Obj} (a : Acc (aux R) u) : Acc R u := by
    induction a with
    | intro _ _ ih => exact .intro _ fun v e => ih v (.inl e)
  have lift {u : Obj} (a : Acc R u) (e : u.2 = []) : Acc (aux R) u := by
    induction a with
    | intro u _ ih =>
      constructor
      rintro v (m|m)
      · exact ih _ m (down v u m e)
      exact (m.2 e).elim
  refine ⟨fun ⟨a,m⟩ => ⟨sub a,aux_support a,?_⟩,fun ⟨a,e,m⟩ => ⟨lift a e,.inl m⟩⟩
  exact m.resolve_right (fun j => j.2 (aux_support a))

theorem well : WellFounded C.E := by
  have acc {x : Obj} (h : Acc C.mem x) : Acc C.E x := by
    induction h with
    | intro x _ ih => exact .intro x (fun y m => ih y m.2)
  exact ⟨fun x => .intro x (fun _ m => acc (m.1.inv m.2))⟩

variable {α : Type} {x y : Obj} {f : X → X} {w v : World} {σ τ : α → Obj} {s : List α}

def Same (x y : Obj) := Acc C.mem x ∨ Acc C.mem y → x = y
structure Match (s : List α) (σ τ : α → Obj) : Prop where
  same : ∀ i ∈ s, C.Same (σ i) (τ i)
  eq : ∀ i ∈ s, ∀ j ∈ s, σ i = σ j ↔ τ i = τ j

variable {C}

theorem Match.symm (h : Match C s σ τ) : Match C s τ σ :=
  ⟨fun i m g => (h.same i m g.symm).symm,fun i m j n => (h.eq i m j n).symm⟩

theorem Match.sub {r : List α} (h : Match C s σ τ) (e : r ⊆ s) : Match C r σ τ :=
  ⟨fun i m => h.same i (e m),fun i m j n => h.eq i (e m) j (e n)⟩

variable (C)

theorem moved {q : ℕ} (k : Keep w v q f) (a : Ready w σ) (s : List α) :
    Match C s σ (shift f ∘ σ) := by
  refine ⟨fun i _ h => ?_,fun i _ j _ => ⟨congrArg _,faithful k (a i) (a j)⟩⟩
  rcases h with h|h
  · exact Prod.ext rfl (by simp [shift,C.support h])
  have e := C.support h
  simp [shift] at e
  exact Prod.ext rfl (by simp [shift,e])

def Rich (P : Obj → Prop) := (∀ u, Acc C.mem u → P u) ∧
  ∀ s : List Obj, ∃ u, P u ∧ ¬Acc C.mem u ∧ u ∉ s

theorem rich (h : w.S.Nonempty) : C.Rich (Avail w) := by
  obtain ⟨a,m⟩ := h
  refine ⟨fun _ r => by simp [Avail,C.support r],fun s => ?_⟩
  obtain ⟨n,t⟩ := Infinite.exists_notMem_finset (s.map Prod.fst).toFinset
  refine ⟨(n,[a]),by simpa [Avail] using m,fun r => ?_,fun r => t ?_⟩
  · have e := C.support r; cases e
  exact List.mem_toFinset.mpr (List.mem_map_of_mem (f := Prod.fst) r)

theorem full : C.Rich (fun _ => True) := by
  obtain ⟨a,d,e,_⟩ := graph.pair 0
  let w : World := ⟨d,{a.val},by simpa using (show a.val < d.val from e),∅,0⟩
  refine ⟨fun _ _ => trivial,fun s => ?_⟩
  obtain ⟨u,_,t,l⟩ := (C.rich (w := w) ⟨_,Finset.mem_singleton_self _⟩).2 s
  exact ⟨u,trivial,t,l⟩

variable {C}

theorem Match.more {P : Obj → Prop} (h : Match C s σ τ) (r : C.Rich P) (a : ∀ i, P (τ i))
    (x : Obj) (b : List (Option α)) (sub : ∀ i, some i ∈ b → i ∈ s) :
    ∃ y, P y ∧ Match C b (extend σ x) (extend τ y) := by
  have choose : ∃ y, P y ∧ C.Same x y ∧ ∀ i ∈ s, x = σ i ↔ y = τ i := by
    by_cases g : ∃ j ∈ s, x = σ j
    · obtain ⟨j,t,rfl⟩ := g; exact ⟨_,a j,h.same j t,h.eq j t⟩
    by_cases ax : Acc C.mem x
    · refine ⟨x,r.1 _ ax,fun _ => rfl,fun i m => ⟨fun e => ?_,fun e => ?_⟩⟩
      · exact e.trans (h.same i m (.inl (e ▸ ax)))
      exact e.trans (h.same i m (.inr (e ▸ ax))).symm
    obtain ⟨y,p,u,l⟩ := r.2 (s.map τ)
    refine ⟨y,p,fun h => (h.elim ax u).elim,fun i m => ⟨fun e => (g ⟨_,m,e⟩).elim,fun e => ?_⟩⟩
    exact (l (List.mem_map.mpr ⟨i,m,e.symm⟩)).elim
  obtain ⟨y,t,k,e⟩ := choose
  refine ⟨y,t,fun i u => ?_,fun i u j l => ?_⟩
  · cases i with
    | none => exact k
    | some i => exact h.same i (sub i u)
  cases i <;> cases j
  · simp
  · exact e _ (sub _ l)
  · exact (eq_comm.trans (e _ (sub _ u))).trans eq_comm
  exact h.eq _ (sub _ u) _ (sub _ l)

theorem Match.mem (h : Match C s σ τ) {i j : α} (m : i ∈ s) (n : j ∈ s)
    (t : C.E (σ i) (σ j)) : C.E (τ i) (τ j) := by
  rwa [← h.same i m (.inl (t.1.inv t.2)),← h.same j n (.inl t.1)]

theorem transfer (A : N α) (h : Match C A.params σ τ) :
    N.Holds C.ambient σ A ↔ N.Holds C.ambient τ A := by
  induction A with
  | atom b e i j =>
    have u : i ∈ (N.atom b e i j).params := List.mem_cons_self
    have v : j ∈ (N.atom b e i j).params := List.mem_cons_of_mem _ List.mem_cons_self
    have m : C.E (σ i) (σ j) ↔ C.E (τ i) (τ j) := ⟨h.mem u v,h.symm.mem u v⟩
    cases e <;> cases b <;> simp [N.Holds,sign,Mem,ambient,m,h.eq i u j v]
  | bin b A C ih jh =>
    have u := ih (h.sub (by simp [N.params]))
    have t := jh (h.sub (by simp [N.params]))
    cases b <;> simp [N.Holds,u,t]
  | quant b A ih =>
    have more {σ τ} (j : Match C (N.quant b A).params σ τ) (x : Obj) :
        ∃ y, N.Holds C.ambient (extend σ x) A ↔ N.Holds C.ambient (extend τ y) A := by
      obtain ⟨y,_,e⟩ := j.more C.full (fun _ => trivial) x A.params (fun _ => (N.mem_quant ..).mpr)
      exact ⟨y,ih e⟩
    cases b
    · constructor
      · intro g y; obtain ⟨x,k⟩ := more h.symm y; exact k.mpr (g x)
      intro g x; obtain ⟨y,k⟩ := more h x; exact k.mpr (g y)
    constructor
    · rintro ⟨x,g⟩; obtain ⟨y,k⟩ := more h x; exact ⟨y,k.mp g⟩
    rintro ⟨y,g⟩; obtain ⟨x,k⟩ := more h.symm y; exact ⟨x,k.mp g⟩

end Columns
end R5KFairRegular
