import R5KSeedSourceGate

/-! 先在任意标记模型中证明分段合并保留良序。 -/
set_option autoImplicit false
noncomputable section
namespace R5KSeedSource
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration Geo OmegaY.PTO Gap
open Second Thin Reduct GapStudy.Separation R5KFullRoute Ordinal
open scoped Classical

variable {N : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

abbrev Linear (W : ℕ → N → N → Prop) (d : Option ℕ) :=
  IsStrictTotalOrder {x // Descent.inside W d x} (fun x y => W lex x.val y.val)

section Internal
variable [LinearOrder N] [Zero N] (R : RawModel W) {p q : Option ℕ} (a : ℕ)

include R in
theorem linear_join (lp : Linear W p) (lq : Linear W q) : Linear W (either a p q) := by
  let S := fun x => R.left x < num R a
  let A := {x // Descent.inside W (either a p q) x}
  have low (x : A) (h : S x.val) : Descent.inside W p x.val :=
    ((either_iff R a p q _).mp x.property).elim And.right (fun k => (k.1 h).elim)
  have high (x : A) (h : ¬ S x.val) : Descent.inside W q x.val :=
    ((either_iff R a p q _).mp x.property).elim (fun k => (h k.1).elim) And.right
  have up (x y : A) (u : S x.val) (v : ¬ S y.val) : W lex x.val y.val :=
    (lex_iff R _ _).mpr (.inl (lt_of_lt_of_le u (not_lt.mp v)))
  refine { irrefl := ?_, trans := ?_, trichotomous := ?_ }
  · intro x y u v
    by_cases h : S x.val
    · have j : S y.val := Classical.byContradiction fun t => u (up x y h t)
      exact Subtype.ext (congrArg (fun x : {x // Descent.inside W p x} => x.val) (lp.trichotomous ⟨_,low x h⟩ ⟨_,low y j⟩ u v))
    have j : ¬ S y.val := fun t => v (up y x t h)
    exact Subtype.ext (congrArg (fun x : {x // Descent.inside W q x} => x.val) (lq.trichotomous ⟨_,high x h⟩ ⟨_,high y j⟩ u v))
  · intro x t
    by_cases h : S x.val
    · exact lp.irrefl ⟨_,low x h⟩ t
    exact lq.irrefl ⟨_,high x h⟩ t
  · intro x y z u v
    by_cases h : S z.val
    · have j : S y.val := (asc R _ _ v).trans_lt h
      exact lp.trans ⟨_,low x ((asc R _ _ u).trans_lt j)⟩ ⟨_,low y j⟩ ⟨_,low z h⟩ u v
    by_cases i : S x.val
    · exact up x z i h
    have j : ¬ S y.val := fun l => i ((asc R _ _ u).trans_lt l)
    exact lq.trans ⟨_,high x i⟩ ⟨_,high y j⟩ ⟨_,high z h⟩ u v
end Internal

theorem induct_join [Nonempty N] (m : ModelOf paBase W D) {p q : Option ℕ}
    (a : ℕ) (ip : Descent.OnDomain W D p lex) (iq : Descent.OnDomain W D q lex) :
    Descent.OnDomain W D (either a p q) lex := by
  intro Y hy prog z hz
  obtain ⟨O,ord,o,s,pred,_⟩ := m.pa
  obtain ⟨l,zero,R,eq⟩ := RawModel.of_raw O ord o s pred (m.ti_with hy)
  let S := fun x => R.left x < num R a
  have g : Ad R.M S := by
    unfold S
    rw [R.fl]
    exact (show Fn R.M R.M.left from R.M.left_fn).lt (R.M.K _)
  have b : Ad R.M Y := by rw [Ad,eq]; exact Definable.predicate _ _
  have gl := g.imp b
  have gr := g.neg.imp b
  rw [Ad,eq] at gl gr
  have low : ∀ x, Descent.inside W p x → S x → Y x := by
    refine ip _ (m.closed hy gl) ?_
    intro x hx ih h
    apply prog x ((either_iff R a p q _).mpr (.inl ⟨h,hx⟩))
    intro y hy e
    have u : S y := (asc R _ _ e).trans_lt h
    exact ih y (((either_iff R a p q _).mp hy).elim And.right (fun k => (k.1 u).elim)) e u
  have high : ∀ x, Descent.inside W q x → ¬ S x → Y x := by
    refine iq _ (m.closed hy gr) ?_
    intro x hx ih h
    apply prog x ((either_iff R a p q _).mpr (.inr ⟨h,hx⟩))
    intro y hy e
    rcases (either_iff R a p q _).mp hy with ⟨u,v⟩|⟨u,v⟩
    · exact low y v u
    exact ih y v e u
  exact ((either_iff R a p q _).mp hz).elim (fun h => low z h.2 h.1) (fun h => high z h.2 h.1)
end R5KSeedSource
