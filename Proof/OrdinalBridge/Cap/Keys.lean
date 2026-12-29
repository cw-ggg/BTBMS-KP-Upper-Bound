import OrdinalBridge.Cap.Marked

/-! Each slot remembers the low point, the supplier row and the centre for a later control. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Nested
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO TBMS.PTO
open Forest (attach After join_eq tail_step)
open scoped Ordinal
noncomputable section
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z v : X} {I J S T : Finset X}
  {k q j t u a b h : ℕ} {C : Env X} {V B Y A : Diagram} {ρ : ℕ → ℕ}
structure Slot where
  a : ℕ
  b : ℕ
  d : ℕ
structure Key where
  h : ℕ
  slots : List Slot

def blank : Key := ⟨0,[]⟩
def Key.add (m : Key) (a b d : ℕ) : Key := ⟨m.h,⟨a,b,d⟩ :: m.slots⟩
def Key.size (m : Key) := m.slots.length
def Sub (o m : Key) := o.h = m.h ∧ o.slots <:+ m.slots
def Use (m P : Key) (a b d : ℕ) := Sub (P.add a b d) m
def Live (m P : Key) (a b : ℕ) := ∃ d, Use m P a b d
def Low (m : Key) (t : ℕ) := m.h < t ∧ ∀ s ∈ m.slots, s.a < t ∧ s.b < t ∧ s.d < t
def Good (m : Key) (t : ℕ) := 1 < m.h ∧ ∀ P a b d, Use m P a b d → Low P a ∧ a < b ∧ b ≤ d ∧ d ≤ t
variable {m P o F : Key} {d c e i : ℕ}

theorem Sub.refl (m : Key) : Sub m m := ⟨rfl,List.suffix_refl _⟩
theorem Sub.trans (l : Sub o m) (h : Sub m P) : Sub o P := ⟨l.1.trans h.1,l.2.trans h.2⟩
theorem Sub.more (m : Key) (a b d : ℕ) : Sub m (m.add a b d) := ⟨rfl,List.suffix_cons ..⟩
theorem Use.tail (l : Use m P a b d) : Sub P m := (Sub.more _ _ _ _).trans l
theorem Use.more (g : Use m P a b d) (l : Sub m o) : Use o P a b d := Sub.trans g l
theorem Use.base (l : Use m P a b d) : P.h = m.h := l.1
theorem Use.len (l : Use m P a b d) : P.size < m.size := l.2.length_le

theorem Use.cases (l : Use (m.add c e i) P a b d) :
    (P = m ∧ a = c ∧ b = e ∧ d = i) ∨ Use m P a b d := by
  obtain ⟨h,pre,hp⟩ := l
  cases pre with
  | nil =>
    simp only [Key.add,List.nil_append,List.cons.injEq,Slot.mk.injEq] at hp
    exact .inl ⟨by cases P;cases m;simp_all [Key.add],hp.1⟩
  | cons s S => exact .inr ⟨h,S,(List.cons.inj hp).2⟩

theorem Good.sub (g : Good m t) (l : Sub o m) : Good o t :=
  ⟨l.1.symm ▸ g.1,fun _ _ _ _ e => g.2 _ _ _ _ (e.more l)⟩

theorem Good.low (g : Good m t) (ht : m.h ≤ t) : Low m (t+1) := by
  refine ⟨by omega,?_⟩
  intro s hs
  obtain ⟨A,B,e⟩ := List.append_of_mem hs
  have p : Use m ⟨m.h,B⟩ s.a s.b s.d := ⟨rfl,A,by simp [Key.add,e]⟩
  have := g.2 _ _ _ _ p;omega

theorem Good.add (g : Good m t) (l : Low m a) (p : a < b) (r : b ≤ d) (v : d ≤ u) (w : t ≤ u) :
    Good (m.add a b d) u := by
  refine ⟨g.1,?_⟩
  intro P a' b' d' use
  rcases use.cases with ⟨rfl,rfl,rfl,rfl⟩|h
  · exact ⟨l,p,r,v⟩
  obtain ⟨i,j,k,y⟩ := g.2 _ _ _ _ h
  exact ⟨i,j,k,y.trans w⟩

theorem Low.add (l : Low m a) (p : a < b) (r : b ≤ d) (v : d < t) : Low (m.add a b d) t := by
  have := l.1
  refine ⟨show m.h < t by omega,?_⟩
  intro s hs
  rcases List.mem_cons.mp hs with rfl|h
  · simp only;omega
  have := l.2 _ h;omega

structure Scale (L : ℕ → ℕ → Prop) (q : ℕ) (ρ : ℕ → ℕ) : Prop where
  base : ρ 0 = q
  up : ∀ {i j}, i < j → L (ρ i) (ρ j)

theorem Scale.down (s : Scale L q ρ) (l : i ≤ j) (e : W.edge (ρ j) x y) : W.edge (ρ i) x y := by
  rcases l.eq_or_lt with rfl|v
  · exact e
  exact W.weaken e (s.up v)

theorem Scale.floor (s : Scale L q ρ) (e : W.edge (ρ j) x y) : W.edge q x y := by
  rw [←s.base];exact s.down (Nat.zero_le _) e

inductive Global : Key → ℕ → ℕ → Key → Diagram → Prop
  | first (u : ℕ) : Global blank 0 u ⟨u+1,[]⟩ [⟨1,[0,1,u+1],[]⟩]
  | pair (h u : ℕ) (p : 0 < h) : Global ⟨h,[]⟩ h u ⟨h,[]⟩ [⟨2,[0,1,h,u+1],[]⟩]
  | triple (m : Key) (t u : ℕ) (p : m.h < t) : Global m t u ((Key.mk m.h []).add t (u+1) (u+1)) (lead m.h t u)

inductive Local (P : Key) (a b d : ℕ) : ℕ → ℕ → Key → Diagram → Prop
  | one (u : ℕ) : Local P a b d b u (P.add a b (u+1)) [⟨1,[a,b,u+1],[]⟩]
  | two (t u : ℕ) : Local P a b d t u (P.add a b d) [⟨2,[a,b,t,u+1],[]⟩]
  | three (t u : ℕ) (j : d < t) : Local P a b d t u ((P.add a b d).add t (u+1) (u+1)) [⟨3,[a,b,d,t,u+1],[]⟩]
#print axioms Good.add
#print axioms Scale.down
end
end OrdinalBridge.TbmsLower.Higher.Multi.Nested
