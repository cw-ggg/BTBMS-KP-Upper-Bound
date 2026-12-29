import R5KWideTransferGate

/-! 一次固定无穷母表。任意有限的旧右端同时向左反射，保持早先所有登记。 -/
set_option autoImplicit false
noncomputable section
namespace R5KWideTransfer
open BTBMS R5KLowerRestart Route FairRun R5KLowerGap

abbrev bill (n : ℕ) : Cost X := fun _ => J n
abbrev link (n : ℕ) (x y : X) := route.Edge x y (bill n)
abbrev Record := ℕ × X
abbrev Valid (x : Record) := link x.1 x.2 a
abbrev Extend (x y : Record) := x.1 < y.1 ∧ link x.1 x.2 y.2

theorem push (S : Finset Record) (h : ∀ x ∈ S, Valid x) :
    ∃ y, Valid y ∧ ∀ x ∈ S, Extend x y := by
  let n := S.sup Prod.fst + 1
  let A := S.toList.map fun x => (x.2,a,bill x.1)
  have ctrl : route.Edge a b (fun _ => R5KLowerGap.top) := graph.initial
  have pay : link n a b := weaken ctrl (Price.rung_fits n 0) (between n).1 (between n).2.le
  obtain ⟨f,r⟩ := batch fair ctrl (a :: S.toList.map Prod.snd) (by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact before
    obtain ⟨v,k,rfl⟩ := List.mem_map.mp hx
    exact (h v (Finset.mem_toList.mp k)).lt.trans before) A (by
      intro x hx
      obtain ⟨v,k,rfl⟩ := List.mem_map.mp hx
      exact ⟨h v (Finset.mem_toList.mp k),before⟩) [(a,bill n)] (by
        intro x hx
        obtain rfl := List.mem_singleton.mp hx
        exact ⟨pay,0,fun _ _ => (between n).2⟩)
  refine ⟨(n,f a),r.terminal _ List.mem_cons_self,?_⟩
  intro x k
  have fixed := r.fixed x.2 (List.mem_cons_of_mem _ (List.mem_map.mpr
    ⟨x,Finset.mem_toList.mpr k,rfl⟩)) (h x k).lt
  have v : link x.1 (f x.2) (f a) := r.edges (x.2,a,bill x.1) (List.mem_map.mpr
    ⟨x,Finset.mem_toList.mpr k,rfl⟩)
  rw [fixed] at v
  exact ⟨Nat.lt_succ_of_le (Finset.le_sup k),v⟩

structure Mother where
  slot : ℕ → X
  below : ∀ i, link i (slot i) a
  edge : ∀ {i j}, i < j → link i (slot i) (slot j)

theorem reduce {x y : X} {i j : ℕ} (l : i ≤ j) (h : link j x y) : link i x y :=
  weaken h (Price.rung_fits i 0) (between i).1 (prices.monotone l)

theorem available : Nonempty Mother := by
  obtain ⟨f,h,m⟩ := exists_seq_of_forall_finset_exists Valid Extend push
  have inc : StrictMono (fun i => (f i).1) := fun _ _ l => (m _ _ l).1
  exact ⟨⟨fun i => (f i).2,fun i => reduce (inc.id_le i) (h i),
    fun {i j} l => reduce (inc.id_le i) (m i j l).2⟩⟩

def mother : Mother := Classical.choice available

theorem Mother.mono (W : Mother) : StrictMono W.slot := fun _ _ l => (W.edge l).lt

theorem Mother.uniform (W : Mother) {i j n : ℕ} (k : n ≤ i) (l : i < j) :
    link n (W.slot i) (W.slot j) := reduce k (W.edge l)

#print axioms mother
end R5KWideTransfer
