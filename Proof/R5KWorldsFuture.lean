import R5KTripleBase
import R5KWorldsRank

/-! Prefix composition. The edge into the pivot is first internal and only
then terminal. No comparison between the two sets of numbers is reversed. -/
set_option autoImplicit false
namespace R5KWorlds
open R5KTriple R5KCollapse QB QB.History
variable {n : ℕ} {P : Route n} {u v w : World P} {x y : P.Name}
  {f g : P.Name → P.Name} {q : Word P.Name}

theorem whole (m : x ∈ w.S) : InPrefix w w.d x := ⟨m,w.below _ m⟩

theorem earlier (k : InPrefix w y x) {a : P.Name} (h : InPrefix w x a) : InPrefix w y a :=
  ⟨h.1,h.2.trans k.2⟩

theorem subplace (p : Place w v y f) (k : InPrefix w y x) {a : P.Name}
    (h : InPrefix w x a) : InPrefix v (f x) (f a) :=
  ⟨p.mem (earlier k h),p.mono (earlier k h) k h.2⟩

theorem relist (p : Place w v y f) (k : InPrefix w y x) (h : Listed w x q) :
    Listed v (f x) (rename f q) := by
  refine ⟨by rw [shape_rename]; exact p.shapes h.1,?_⟩
  intro a m
  obtain ⟨b,hb,rfl⟩ := rename_visible.mp m
  exact subplace p k (h.2 b hb)

theorem enlist (k : InPrefix w y x) (h : Listed w x q) : Listed w y q :=
  ⟨h.1,fun a m => earlier k (h.2 a m)⟩

theorem compose (p : Place w v y f) (k : InPrefix w y x) (r : Future v u (f x) g) :
    Future w u x (g ∘ f) where
  mem h := r.mem (subplace p k h)
  mono h j l := r.mono (subplace p k h) (subplace p k j)
    (p.mono (earlier k h) (earlier k j) l)
  left h := (r.left (subplace p k h)).trans (p.left (earlier k h))
  shapes := p.shapes.trans r.shapes
  nums := p.nums.trans r.nums
  inside h j l e := by
    rw [← rename_twice]
    exact r.inside (subplace p k h) (subplace p k j) (relist p k l)
      (p.inside (earlier k h) (earlier k j) (enlist k l) e)
  at_mem := k.1
  end_le := r.end_le.trans (p.left k)
  terminal h l e := by
    rw [← rename_twice]
    exact r.terminal (subplace p k h) (relist p k l)
      (p.inside (earlier k h) k (enlist k l) e)

theorem shortened (r : Future w v x f) : v.d < w.d :=
  r.end_le.trans_lt (w.below x r.at_mem)

def add (w : World P) (i : ℕ) : World P :=
  { w with A := insert i w.A, nonempty := ⟨i,Finset.mem_insert_self ..⟩ }

theorem add_keep (w : World P) (i : ℕ) (q : Word P.Name) : Keep w (add w i) q id where
  mem h := h.1
  mono _ _ l := l
  left _ := le_rfl
  shapes := Finset.Subset.refl _
  nums := Finset.subset_insert ..
  inside _ _ _ e := by rw [R5KTriple.rename_id]; exact e
  terminal _ _ _ e := by rw [R5KTriple.rename_id]; exact e

theorem add_lose {ρ : ℕ → Ordinal.{0}} {o : P.Name → Ordinal.{0}}
    (h : Lose ρ o w) {i : ℕ} (l : o w.d < ρ i) : Lose ρ o (add w i) := by
  intro j m
  rcases Finset.mem_insert.mp m with rfl|m
  · exact l
  exact h _ m

#print axioms compose
end R5KWorlds
