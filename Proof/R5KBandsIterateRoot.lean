import R5KBandsIteratePoints

/-! 高档移动单键上每降一次根，就能完整保留低档的全带种子。 -/
set_option autoImplicit false
noncomputable section
namespace R5KBandsIterate
open R5KLowerRestart R5KLowerRestart.FairRun OmegaY.PTO OmegaY.Keys R5KFullRoute Ordinal
open R5KPriceRanks.Moving (C val)
open R5KLowerGap (J prices between)

abbrev toll (x : C) := R5KPriceRanks.Moving.fee 1 (axis 0 x)

def Root (t p E : C) := t ≤ p ∧ FairRun.route.Edge (val p) (val E) (toll t)

variable {t p E s : C}

theorem Root.strong (h : Root t p E) : Strong p E := by
  have f := Price.rung_fits 1 0
  have l := Route.legal_roll (P:=FairRun.route) (x:=val p) (fun _ => val p) f (between 1).1
    (fun _ _ _ k => (Nat.not_lt_zero _ k).elim) (fun _ k => (Nat.not_lt_zero _ k).elim)
  rw [Route.roll_const f] at l
  exact h.2.lower fair l ⟨0,fun _ _ => (prices (by decide : 1 < 3)).trans_le (R5KPriceRanks.Moving.floor 1 _ _)⟩

theorem root (h : Edge 5 (val p) (val E)) : Root p p E :=
  ⟨le_rfl,h.lower fair (R5KPriceRanks.Moving.legal ((axis_fits _ _ _).mpr le_rfl)) ⟨0,fun _ _ => R5KPriceRanks.Moving.roof _ _ _⟩⟩

theorem fixedCost (g : X → X) (a : g (val s) = val s) : Route.act g (toll s) = toll s := by
  let u := fun _ : Fin 1 => s
  have e := R5KPriceRanks.Moving.natural u u g (fun _ => a) 1 (axisTerm 0 0)
  rw [axis_eq] at e; exact e

theorem Root.drop (h : Root t p E) (l : s < t) (S : List C) (bd : ∀ z ∈ S, z < p) :
    ∃ x, x < p ∧ Root s x p ∧ ∀ z ∈ S, z < x := by
  have sp := l.trans_le h.1
  have ch : FairRun.route.Cheaper (toll s) (toll t) :=
    R5KPriceRanks.Moving.cheaper (.inr ⟨rfl,headKey_lt l _ _⟩)
  have e := h.2.lower fair (R5KPriceRanks.Moving.legal ((axis_fits _ _ _).mpr sp.le)) ch
  let L := (s::S).map val
  have low : ∀ a ∈ L, a < val p := by
    intro a m; obtain ⟨z,k,rfl⟩ := List.mem_map.mp m
    rcases List.mem_cons.mp k with rfl|m
    · exact sp
    exact bd z m
  let u : Fin 1 → C := fun _ => p
  obtain ⟨v,g,_,below,_,same,r,_,_⟩ := together u 0
    (fun a b k => (k.ne (Subsingleton.elim _ _)).elim) (y:=E) (fun _ => h.2.lt) h.2
    (fun _ : Unit => 1) 1 (val p::L) (List.forall_mem_cons.mpr
      ⟨h.2.lt,fun z m => (low z m).trans h.2.lt⟩) [] (by simp)
    [(val p,toll s)] (by intro z m; obtain rfl := List.mem_singleton.mp m; exact ⟨e,ch⟩)
  have fixed (z) (m : z ∈ s::S) := r.fixed _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (f:=val) m)) (low _ (List.mem_map_of_mem m))
  have high (z) (m : z ∈ s::S) : z < v 0 := by
    change val z < val (v 0)
    rw [same,← fixed z m]
    exact r.mono _ (List.mem_cons_of_mem _ (List.mem_map_of_mem m)) _ List.mem_cons_self
      (low _ (List.mem_map_of_mem m))
  refine ⟨v 0,below _,⟨(high s List.mem_cons_self).le,?_⟩,fun z m => high z (List.mem_cons_of_mem _ m)⟩
  rw [same,← fixedCost g (fixed s List.mem_cons_self)]
  exact r.terminal _ List.mem_cons_self
end R5KBandsIterate
