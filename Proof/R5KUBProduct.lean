import R5KUBRead

/-! 每批有限请求只用一个无搜索良序。下降高度超过阈值时，真算术下仍有反例。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace R5KUB
open OneY.PairPTO OneY.PairPTO.ACA Calibration Geo Second R5KFullRoute
open OmegaY.PTO.Gap Thin Reduct GapStudy.Separation
open R5KClosure (left_pr right_pr lab)
open scoped Classical

variable {k : ℕ}

theorem external (h : Tall (standard k)) (d : PrimrecRel (standard k)) :
    ∃ T : Presentation, NoSearch T.index ∧ κ ≤ T.otp ∧
    ∀ {N : Type} [Nonempty N] {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop},
      ModelOf numberTruth W D → Induct D (W k) → Induct D (W (indexOf T.index)) := by
  obtain ⟨c,ns,e⟩ := plain (together_pr d)
  have w : IsWellOrder ℕ (R5KClosure.tree (together (standard k))) :=
    R5KClosure.tree_wo R5KUniformSource.host.full.wo (fun _ _ t => R5KClosure.sound _ _ _ t.1)
  obtain ⟨T,p,t,j⟩ := linearize ns e w
  have tall : Tall T.lt := t.symm ▸ h.together.tree
  refine ⟨T,p,le_of_not_gt fun b => tall.excludes ((small_order T.wo).mpr b),?_⟩
  intro N _ W D m u Y hy step
  have z : Induct D (W (indexOf c)) := pull m (right_pr (right_pr Primrec.id))
    (fun x y a => (show together (standard k) x y from e ▸ a).2) u
  obtain ⟨O,ord,o,s,pred⟩ := (OmegaY.PTO.Sentence.raw_of_truth m).raw
  obtain ⟨lo,ze,R,eq⟩ := RawModel.of_raw O ord o s pred (m.ti_with hy)
  have y : Ad R.M Y := by rw [Ad,eq]; exact Definable.predicate _ _
  apply j R _ Y y step
  intro Z hz
  rw [Ad,eq] at hz
  exact z Z (m.closed hy hz)

def Scene {U : Type} (V : Relation U) (H : HeadData V) :=
  Schema.Models V Schema.Marked ∧ ModelOf numberTruth (Eliminate.relation H) (Reals V)

abbrev Claim {U : Type} {V : Relation U} (H : HeadData V) (k : ℕ) :=
  Induct (Reals V) (Eliminate.relation H k)

theorem counter (h : Tall (standard k)) (d : PrimrecRel (standard k)) :
    ∃ (U : Type) (V : Relation U) (H : HeadData V), Scene V H ∧ ¬Claim H k := by
  by_contra! bad
  obtain ⟨T,ns,l,i⟩ := external h d
  have b : R5KZero.Arithmetic T := by
    intro U _ V m H t
    obtain ⟨_,g⟩ := Bare.named H
    letI : Nonempty (Num V) := g.frame.sorts.num
    exact i t (bad U V H ⟨m,t⟩)
  obtain ⟨B,n,p,q⟩ := R5KZero.guarded ns b
  exact (l.trans_lt q).not_ge (R5KStrictAudit.below_norm n p).le

structure Batch (s : Set ℕ) (k : ℕ) : Prop where
  high : Tall (standard k)
  fast : PrimrecRel (standard k)
  reflect : ∀ {N : Type} [Nonempty N] {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop},
    ModelOf numberTruth W D → ∀ a ∈ s, Induct D (W a) → Induct D (W k)

theorem batch {s : Set ℕ} (f : s.Finite) (h : ∀ i ∈ s, Tall (standard i)) :
    ∃ k, Batch s k := by
  induction s, f using Set.Finite.induction_on with
  | empty =>
    have q : PrimrecRel (fun _ _ : ℕ => True) :=
      (Primrec.eq.comp (Primrec.fst (α:=ℕ) (β:=ℕ)) Primrec.fst).of_eq (fun _ => by simp)
    obtain ⟨j,e⟩ := standard_names (fun _ _ => True) q.computablePred.to_re
    refine ⟨j,?_,?_,fun _ _ t => (Set.notMem_empty _ t).elim⟩
    · rw [e]; exact tall_of_chain (g:=id) (fun _ => trivial)
    · rw [e]; exact q
  | @insert a s _ _ ih =>
    obtain ⟨k,t⟩ := ih (fun i hi => h i (.inr hi))
    have z := h a (.inl rfl)
    have p : PrimrecRel (tensor (timed a) (standard k)) :=
      ((timed_pr a).comp (left_pr Primrec.fst) (left_pr Primrec.snd)).and
        (t.fast.comp (right_pr Primrec.fst) (right_pr Primrec.snd))
    obtain ⟨j,e⟩ := standard_names _ p.computablePred.to_re
    refine ⟨j,e.symm ▸ z.timed.tensor t.high,e.symm ▸ p,?_⟩
    intro N _ W D m b l u
    rcases l with rfl | l
    · apply pull m (left_pr (left_pr Primrec.id)) _ u
      intro i v g
      rw [e] at g
      exact ⟨_,g.1⟩
    apply pull m (right_pr Primrec.id) _ (t.reflect m b l u)
    intro i v g
    rw [e] at g
    exact g.2

theorem simultaneous {s : Set ℕ} (f : s.Finite) (h : ∀ i ∈ s, Tall (standard i)) :
    ∃ (U : Type) (V : Relation U) (H : HeadData V), Scene V H ∧ ∀ a ∈ s, ¬Claim H a := by
  obtain ⟨_,b⟩ := batch f h
  obtain ⟨U,V,H,m,d⟩ := counter b.high b.fast
  letI : Nonempty U := ⟨H.omega⟩
  obtain ⟨_,g⟩ := Bare.named H
  letI : Nonempty (Num V) := g.frame.sorts.num
  exact ⟨U,V,H,m,fun a l z => d (b.reflect m.2 a l z)⟩

end R5KUB
