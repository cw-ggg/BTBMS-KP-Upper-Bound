import Packed

/-! Uniform Δ₀ definitions. The formula is chosen before the universe,
relation and assignment. Slot n is the next fresh variable. -/
namespace R4Logic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Reduct Formula Function
open R3Logic

abbrev Predicate := (U : Type) → Relation U → (ℕ → U) → Prop

def Small (n : ℕ) (P : Predicate) :=
  ∃ p : Formula, Matrix true p ∧ (∀ i, p.free false i → i < n) ∧
    ∀ (U : Type) (V : Relation U) (σ : ℕ → U) (ζ : ℕ → U → Prop),
      p.Real V (fun _ => True) σ ζ ↔ P U V σ

variable {U : Type} (V : Relation U)

def someIn (b : U) (p : U → Prop) := ∃ x, Mem V x b ∧ p x
def allIn (b : U) (p : U → Prop) := ∀ x, Mem V x b → p x

namespace Small
variable {n i j : ℕ} {P Q : Predicate}

theorem equiv (h : Small n P) (e : ∀ U V σ, P U V σ ↔ Q U V σ) : Small n Q := by
  obtain ⟨p,a,b,c⟩ := h
  exact ⟨p,a,b,fun U V σ ζ => (c U V σ ζ).trans (e U V σ)⟩

theorem eq (a : i < n) (b : j < n) : Small n (fun _ _ σ => σ i = σ j) := by
  refine ⟨.eq i j,.eq _ _,?_,fun _ _ _ _ => Iff.rfl⟩
  rintro _ ⟨_,rfl|rfl⟩ <;> assumption

theorem mem (a : i < n) (b : j < n) : Small n (fun _ V σ => Mem V (σ i) (σ j)) := by
  refine ⟨bel i j,.mem _ _,?_,fun _ _ _ _ => Iff.rfl⟩
  rintro _ ⟨_,rfl|rfl⟩ <;> assumption

theorem neg (h : Small n P) : Small n (fun U V σ => ¬P U V σ) := by
  obtain ⟨p,a,b,c⟩ := h
  exact ⟨p.neg,.neg a,b,fun _ _ _ _ => not_congr (c _ _ _ _)⟩

theorem both (h : Small n P) (k : Small n Q) : Small n (fun U V σ => P U V σ ∧ Q U V σ) := by
  obtain ⟨p,a,b,c⟩ := h
  obtain ⟨q,d,e,f⟩ := k
  exact ⟨p.and q,.both a d,fun i u => Or.elim u (b i) (e i),
    fun _ _ _ _ => and_congr (c _ _ _ _) (f _ _ _ _)⟩

theorem imp (h : Small n P) (k : Small n Q) : Small n (fun U V σ => P U V σ → Q U V σ) :=
  (h.both k.neg).neg.equiv fun _ _ _ => by simp

theorem either (h : Small n P) (k : Small n Q) : Small n (fun U V σ => P U V σ ∨ Q U V σ) :=
  (h.neg.both k.neg).neg.equiv fun _ _ _ => by tauto

theorem ex {R : (U : Type) → Relation U → (ℕ → U) → U → Prop} (l : i < n)
    (fresh : ∀ U V σ x, R U V (update σ n x) x ↔ R U V σ x)
    (h : Small (n+1) (fun U V σ => R U V σ (σ n))) :
    Small n (fun U V σ => someIn V (σ i) (R U V σ)) := by
  obtain ⟨p,a,b,c⟩ := h
  refine ⟨bounded n i p,.bd _ _ l.ne' a,?_,?_⟩
  · rintro j ⟨f,m|k⟩
    · exact (m.2.resolve_left (f rfl)) ▸ l
    exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (b j k)) (f rfl)
  intro U V σ ζ
  simp only [bounded,bel,Real,update_self,update_of_ne l.ne,someIn,Mem,c,fresh]

theorem all {R : (U : Type) → Relation U → (ℕ → U) → U → Prop} (l : i < n)
    (fresh : ∀ U V σ x, R U V (update σ n x) x ↔ R U V σ x)
    (h : Small (n+1) (fun U V σ => R U V σ (σ n))) :
    Small n (fun U V σ => allIn V (σ i) (R U V σ)) :=
  (ex (R := fun U V σ x => ¬ R U V σ x) l (fun _ _ _ _ => not_congr (fresh _ _ _ _))
    h.neg).neg.equiv fun _ _ _ => by simp [someIn,allIn]

end Small

macro "bound_step" : tactic => `(tactic| first
  | apply Small.both | apply Small.either | apply Small.neg | apply Small.imp
  | apply Small.eq <;> omega | apply Small.mem <;> omega
  | apply Small.ex <;> [omega; (intros; first | rfl | simp (disch := omega) only [update_of_ne]); skip]
  | apply Small.all <;> [omega; (intros; first | rfl | simp (disch := omega) only [update_of_ne]); skip])

namespace Small
variable {n i j k : ℕ}

theorem empty (h : i < n) : Small n (fun _ V σ => Index.Zero V (σ i)) := by
  apply equiv (P := fun _ V σ => ¬someIn V (σ i) (fun x => x = x))
  · repeat' bound_step
  simp [someIn, Index.Zero]

theorem succ (h : i < n) (t : j < n) : Small n (fun _ V σ => Check.Succ V (σ i) (σ j)) := by
  apply equiv (P := fun _ V σ => Mem V (σ i) (σ j) ∧
    allIn V (σ i) (fun z => Mem V z (σ j)) ∧
    allIn V (σ j) (fun z => Mem V z (σ i) ∨ z = σ i))
  · repeat' bound_step
  intro U V σ
  constructor
  · rintro ⟨a,b,c⟩ z
    exact ⟨c z,fun e => e.elim (b z) (fun t => t.symm ▸ a)⟩
  intro p
  exact ⟨(p _).mpr (.inr rfl),fun z e => (p _).mpr (.inl e),fun z => (p z).mp⟩
end Small

namespace Small
variable {n i j k l : ℕ}

theorem double (a : i < n) (b : j < n) (c : k < n) :
    Small n (fun _ V σ => Graph.Double V (σ i) (σ j) (σ k)) := by
  apply equiv (P := fun _ V σ => Mem V (σ j) (σ i) ∧ Mem V (σ k) (σ i) ∧
    allIn V (σ i) (fun x => x = σ j ∨ x = σ k))
  · repeat' bound_step
  intro U V σ
  constructor
  · rintro ⟨s,t,h⟩ z
    exact ⟨h z,fun e => e.elim (fun p => p.symm ▸ s) (fun p => p.symm ▸ t)⟩
  intro p
  exact ⟨(p _).mpr (.inl rfl),(p _).mpr (.inr rfl),fun z => (p z).mp⟩

theorem pair (a : i < n) (b : j < n) (c : k < n) :
    Small n (fun _ V σ => Graph.Pair V (σ i) (σ j) (σ k)) := by
  apply equiv (P := fun _ V σ => someIn V (σ i) fun s => someIn V (σ i) fun d =>
    Graph.Double V s (σ j) (σ j) ∧ Graph.Double V d (σ j) (σ k) ∧ Graph.Double V (σ i) s d)
  · repeat' first | apply double <;> omega | bound_step
  intro U V σ
  exact ⟨fun ⟨s,_,d,_,e⟩ => ⟨s,d,e⟩,fun ⟨s,d,l,r,e⟩ =>
    ⟨s,(e _).mpr (.inl rfl),d,(e _).mpr (.inr rfl),l,r,e⟩⟩

theorem triple (a : i < n) (b : j < n) (c : k < n) (d : l < n) :
    Small n (fun _ V σ => Triple V (σ i) (σ j) (σ k) (σ l)) := by
  apply equiv (P := fun _ V σ => someIn V (σ i) fun t => someIn V t fun u =>
    Graph.Pair V u (σ j) (σ k) ∧ Graph.Pair V (σ i) u (σ l))
  · repeat' first | apply pair <;> omega | bound_step
  intro U V σ
  constructor
  · exact fun ⟨_,_,u,_,h⟩ => ⟨u,h⟩
  rintro ⟨u,g,h⟩
  obtain ⟨t,e,f⟩ := h.coords.mpr (.inl (rfl : u = u))
  exact ⟨t,e,u,f,g,h⟩
end Small

/-- Read the second coordinate, including the case of a singleton pair. -/
def valueIn (f x : U) (P : U → Prop) :=
  someIn V f fun p => someIn V p fun s => someIn V s fun y => Graph.Pair V p x y ∧ P y

theorem value_iff (f x : U) (P : U → Prop) :
    valueIn V f x P ↔ ∃ y, Graph.Entry V f x y ∧ P y := by
  constructor
  · exact fun ⟨p,h,_,_,y,_,s,t⟩ => ⟨y,⟨p,h,s⟩,t⟩
  rintro ⟨y,⟨p,h,s⟩,t⟩
  obtain ⟨d,e,l⟩ := s.coords.mpr (.inr (rfl : y = y))
  exact ⟨p,h,d,e,y,l,s,t⟩

def rises (f x y : U) := valueIn V f x fun u => valueIn V f y fun v => Mem V u v

theorem rises_iff (f x y : U) : rises V f x y ↔
    ∃ u, Graph.Entry V f x u ∧ ∃ v, Graph.Entry V f y v ∧ Mem V u v := by
  simp only [rises,value_iff]

namespace Small
variable {n i j k : ℕ}

theorem rises_small (a : i < n) (b : j < n) (c : k < n) :
    Small n (fun _ V σ => rises V (σ i) (σ j) (σ k)) := by
  unfold rises valueIn
  repeat' first | apply pair <;> omega | bound_step

theorem uniqueAt (a : i < n) (b : j < n) :
    Small n (fun _ V σ => Graph.UniqueAt V (σ i) (σ j)) := by
  apply equiv (P := fun _ V σ => valueIn V (σ i) (σ j) fun u =>
    ¬valueIn V (σ i) (σ j) (fun v => ¬v = u))
  · unfold valueIn
    repeat' first | apply pair <;> omega | bound_step
  simp only [value_iff,Graph.UniqueAt,not_exists,not_and,not_not,implies_true]

theorem onDomain (a : i < n) (b : j < n) :
    Small n (fun _ V σ => Graph.OnDomain V (σ i) (σ j)) := by
  apply both (P := fun _ V σ => Graph.Clean V (σ i) (σ j))
    (Q := fun _ V σ => allIn V (σ j) (Graph.UniqueAt V (σ i)))
  · apply equiv (P := fun _ V σ => allIn V (σ i) fun p => someIn V (σ j) fun x =>
      someIn V p fun t => someIn V t fun y => Graph.Pair V p x y)
    · repeat' first | apply pair <;> omega | bound_step
    intro U V σ
    constructor
    · intro h p e
      obtain ⟨x,m,_,_,y,_,g⟩ := h p e
      exact ⟨x,y,m,g⟩
    intro h p e
    obtain ⟨x,y,m,g⟩ := h p e
    obtain ⟨t,u,v⟩ := g.coords.mpr (.inr (rfl : y = y))
    exact ⟨x,m,t,u,y,v,g⟩
  repeat' first | apply uniqueAt <;> omega | bound_step
end Small

/-- A bounded characterization with no named constant. Only used on the
readback side with an external descent condition on the members of w. -/
def NumberSet (w : U) :=
  someIn V w (Index.Zero V) ∧
  allIn V w (fun x => someIn V w (Check.Succ V x)) ∧
  allIn V w (fun x => Index.Zero V x ∨ someIn V w (fun i => Check.Succ V i x))

theorem Small.numberSet {n i : ℕ} (a : i < n) :
    Small n (fun _ V σ => NumberSet V (σ i)) := by
  unfold NumberSet
  repeat' first | apply Small.succ <;> omega | apply Small.empty <;> omega | bound_step

#print axioms Small.onDomain
#print axioms Small.numberSet
end R4Logic
