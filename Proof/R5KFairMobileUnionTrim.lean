import R5KFairMobileUnionFork
set_option autoImplicit false
noncomputable section
namespace R5KFairMobileUnion
open Function R5KFairCompile R5KLogic R5KLowerGap R5KFairMobile
open R5KLowerRestart.FairRun (X graph)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KFairAudit R5KFairSimultaneous R5KFairSelect
open R5KWorlds (rank)
variable {α : Type} {w v u : World} {o : OrderD} {ρ : Valuation} {Q : Declared.Order}
  {i L m k n q : ℕ} {f g : X → X} {x : X} {A : N α} {σ : α → U} {τ : α → Obj}
  {a c : α} {F : Set Formula} {Γ : List (N α)} {s : Site} {r : List Bool}

/-- Count all nodes. Height alone does not detect a redundant shorter branch. -/
noncomputable def nodes : {α : Type} → {a c : α} → {Γ : List (N α)} → Tree F a c Γ → ℕ
  | _,_,_,_, .weak _ d | _,_,_,_, .left d | _,_,_,_, .right d
  | _,_,_,_, .ex _ d | _,_,_,_, .all d => nodes d + 1
  | _,_,_,_, .both d e | _,_,_,_, .cut _ d e => nodes d + nodes e + 1
  | _,_,_,_, _ => 1

def Best (d : Tree F a c Γ) := ∀ e : Tree F a c Γ,
  e.height ≤ d.height → e.cuts ≤ d.cuts → nodes d ≤ nodes e

/-- A cut may not have a proof of its conclusion, even on a sublist,
within the height and cut budget and fewer nodes after weakening. -/
noncomputable def Trim : {α : Type} → {a c : α} → {Γ : List (N α)} → Tree F a c Γ → Prop
  | _,_,_,_, .weak _ d | _,_,_,_, .left d | _,_,_,_, .right d
  | _,_,_,_, .ex _ d | _,_,_,_, .all d => Trim d
  | _,_,_,_, .both d e => Trim d ∧ Trim e
  | α,a,c,Γ, .cut A d e => Trim d ∧ Trim e ∧ ∀ {Δ : List (N α)}, Δ ⊆ Γ →
      ∀ t : Tree F a c Δ, t.height ≤ max d.height e.height →
        t.cuts ≤ max A.depth (max d.cuts e.cuts) → nodes d + nodes e ≤ nodes t
  | _,_,_,_, _ => True

theorem Best.trim {d : Tree F a c Γ} (h : Best d) : Trim d := by
  induction d with
  | ident | refl | subst | source | good | test => trivial
  | weak sub d ih | left d ih | right d ih | ex x d ih | all d ih =>
    rw [Trim]; apply ih
    intro r a b
    have q := h (by first | exact .weak sub r | exact .left r | exact .right r | exact .ex x r | exact .all r)
    simp only [Tree.height,Tree.cuts,nodes] at q; omega
  | both d e ih jh | cut A d e ih jh =>
    rw [Trim]
    constructor
    · apply ih; intro r a b
      have q := h (by first | exact .both r e | exact .cut A r e)
      simp only [Tree.height,Tree.cuts,nodes] at q; omega
    try constructor
    · apply jh; intro r a b
      have q := h (by first | exact .both d r | exact .cut A d r)
      simp only [Tree.height,Tree.cuts,nodes] at q; omega
    all_goals
      intro Δ sub t a b
      have q := h (.weak sub t)
      simp only [Tree.height,Tree.cuts,nodes] at q; omega

theorem trim_tree (d : Tree F a c Γ) : ∃ e : Tree F a c Γ,
    e.height ≤ d.height ∧ e.cuts ≤ d.cuts ∧ nodes e ≤ nodes d ∧ Best e ∧ Trim e := by
  classical
  let P (n : ℕ) := ∃ e : Tree F a c Γ, e.height ≤ d.height ∧ e.cuts ≤ d.cuts ∧ nodes e = n
  have ex : ∃ n, P n := ⟨_,d,le_rfl,le_rfl,rfl⟩
  obtain ⟨e,h,c,m⟩ := Nat.find_spec ex
  have best : Best e := fun t a b => m.trans_le (Nat.find_min' ex ⟨t,a.trans h,b.trans c,rfl⟩)
  exact ⟨e,h,c,m.trans_le (Nat.find_min' ex ⟨d,le_rfl,le_rfl,rfl⟩),best,best.trim⟩

theorem Fork.removable (d : Tree F false true [goal Q]) (p : Fork.pair ∈ F) (t : Fork.sep ∈ F) :
    ¬Trim (Fork.tree d p t) := by
  intro h
  rw [Fork.tree,Trim] at h
  have q := h.2.2 (List.Subset.refl _) d
  simp only [Tree.height,Tree.cuts,nodes] at q; omega
end R5KFairMobileUnion
