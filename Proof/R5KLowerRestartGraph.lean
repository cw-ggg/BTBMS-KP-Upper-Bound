import R5KLowerRestartBatch

/-! The literal closed-key projection of the same fair limit. -/
set_option autoImplicit false
namespace R5KLowerRestart
open BTBMS Price
namespace Route
variable {P : Route} {x y : P.Name} {p q : Key}

theorem roll_const {r : Price} (h : FitsAt 0 r) (z : ℕ → P.Name) :
    roll z r = fun _ => r.key := by
  funext u
  exact ((Certificate.scope h).eq (f := u ∘ z) (g := id)
    (fun _ l => (Nat.not_lt_zero _ l).elim)).trans (unit _)

theorem weaken (e : P.Edge x y (fun _ => q)) {r : Price} (fit : FitsAt 0 r)
    (high : mark < r) (lt : r.key ≤ q) : P.Edge x y (fun _ => r.key) := by
  obtain ⟨s,i,j,v,h,rfl,rfl,w⟩ := e
  have l : q = v.key := eval h w
  obtain ⟨_,d,b,a,_⟩ := h
  exact ⟨s,i,j,r,⟨fit.mono (Nat.zero_le _),d,b,le_trans (show r ≤ v from lt.trans_eq l) a,
    high⟩,rfl,rfl,(roll_const fit _).symm⟩

theorem reflect_rung (h : P.Fair) (e : P.Edge x y (fun _ => q)) (n : ℕ)
    (l : R5KLowerGap.J n < q) : ∃ z, z < x ∧ P.Edge z x (fun _ => R5KLowerGap.J n) := by
  have xy : x < y := by
    obtain ⟨_,_,_,_,u,rfl,rfl,_⟩ := e
    exact P.node_strict u.bounds.1 u.bounds.2
  have m := weaken e (rung_fits n _) (R5KLowerGap.between n).1 l.le
  obtain ⟨f,d⟩ := batch h e [x] (by simpa) [] (by simp)
    [(x,fun _ => R5KLowerGap.J n)] (by
      intro v hv
      obtain rfl := List.mem_singleton.mp hv
      exact ⟨m,0,fun _ _ => l⟩)
  exact ⟨_,d.below x List.mem_cons_self,d.terminal _ List.mem_cons_self⟩
end Route

namespace FairRun
noncomputable section
open Route R5KLowerGap

abbrev X := route.Name
abbrev b := route.last
abbrev a := route.node 0 0

theorem one : route.node 0 1 = b := by
  exact (route.node_pos (a := b) (t := 0) le_rfl)

theorem before : a < b := one ▸ route.node_strict (s := 0) (a := 0) (b := 1)
  (by decide) (by rw [route.start.width]; decide)

theorem initial_paid : Paid (route.graph 0) 0 1 Price.top :=
  ⟨top_fits _,Price.top,⟨rfl,rfl,rfl⟩,le_rfl,mark_top⟩

def graph : Graph b where
  a := ⟨a,before⟩
  edge := fun p x y => route.Edge x y (fun _ => p)
  initial := ⟨0,0,1,Price.top,initial_paid,rfl,one.symm,(roll_const (top_fits 0) _).symm⟩
  reflect := fun i e _ l => reflect_rung fair e i l

/-- Reflection of all the true closed-key entries of a finite matrix. -/
theorem batches : graph.Batch := by
  classical
  intro u v q e _ _ S _ l I
  let cl (i : ℕ) : Cost X := fun _ => J i
  let A := ((S ×ˢ S ×ˢ I).filter fun k => graph.edge (J k.2.2) k.1 k.2.1).toList
  let B := ((S ×ˢ I).filter fun k => J k.2 < q ∧ graph.edge (J k.2) k.1 v).toList
  let left := fun k : X × X × ℕ => (k.1,k.2.1,cl k.2.2)
  let last := fun k : X × ℕ => (k.1,cl k.2)
  have iok : ∀ t ∈ A.map left, route.Edge t.1 t.2.1 t.2.2 ∧ t.2.1 < v := by
    intro t ht
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
    simp only [A,Finset.mem_toList,Finset.mem_filter,Finset.mem_product] at hk
    exact ⟨hk.2,l _ hk.1.2.1⟩
  have eok : ∀ t ∈ B.map last, route.Edge t.1 v t.2 ∧ route.Cheaper t.2 (fun _ => q) := by
    intro t ht
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
    simp only [B,Finset.mem_toList,Finset.mem_filter,Finset.mem_product] at hk
    exact ⟨hk.2.2,0,fun _ _ => hk.2.1⟩
  obtain ⟨f,d⟩ := batch fair (c := u) (u := v) (β := fun _ => q) e S.toList
    (by simpa using l) _ iok _ eok
  refine ⟨f,fun _ hx _ hy => d.mono _ (Finset.mem_toList.mpr hx) _ (Finset.mem_toList.mpr hy),
    by simpa using d.below,by simpa using d.fixed,?_,?_⟩
  · intro x hx y hy i hi h
    exact d.edges (left (x,y,i)) (List.mem_map.mpr ⟨(x,y,i),by simp [A,hx,hy,hi,h],rfl⟩)
  · intro x hx i hi lo h
    exact d.terminal (last (x,i)) (List.mem_map.mpr ⟨(x,i),by simp [B,hx,hi,lo,h],rfl⟩)

#print axioms batches
end
end FairRun
end R5KLowerRestart
