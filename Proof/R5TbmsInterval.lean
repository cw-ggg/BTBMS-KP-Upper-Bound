import R5TbmsAddress

/-! A fresh initial-model lower bound above every earlier point, with
    arithmetic room for arbitrary finite compositions and nested copies. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.R5Tbms
open IBLP IBLP.WF030 IBLP.Shift Ordinal TBMS.PTO OneY.PairPTO
open scoped Ordinal
noncomputable section
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  (W : Static L ((· < ·) : X → X → Prop)) {x : X}

def above (xp : x < W.p) : Static L ((· < ·) : Set.Ioi x → Set.Ioi x → Prop) where
  edge i a b := W.edge i a.val b.val
  p := ⟨W.p,xp⟩
  E := ⟨W.E,xp.trans W.lt⟩
  lt := W.lt
  valid := fun e => W.valid e
  weaken := fun e l => W.weaken e l
  trans := fun a b => W.trans a b
  initial := W.initial
  reflect := by
    intro n f c θ u qs m b e
    let F : Fin (n+1) → X := Fin.cons x (fun i => (f i).val)
    have mono : StrictMono F := by
      intro i j h
      cases j using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ h).elim
      | succ j =>
        cases i using Fin.cases with
        | zero => simpa [F] using (show x < (f j).val from (f j).property)
        | succ i => simpa [F] using (show (f i).val < (f j).val from m i j (Fin.succ_lt_succ_iff.mp h))
    have hi (i) : F i < u.val := by
      cases i using Fin.cases with
      | zero => exact u.property
      | succ i => simpa [F] using (show (f i).val < u.val from b i)
    have hit : W.edge θ (F c.succ) u.val := by simpa [F] using e
    obtain ⟨g,s,h,d,k,r⟩ := W.reflect F c.succ qs (fun _ _ l => mono l) hi hit
    have eq : g 0 = x := d 0 (Fin.succ_pos _)
    refine ⟨fun i => ⟨g i.succ,eq.symm.trans_lt (s _ _ (Fin.succ_pos _))⟩,
      fun _ _ l => s _ _ (Fin.succ_lt_succ_iff.mpr l),?_,?_,?_,?_⟩
    · intro i;change g i.succ < (f c).val;simpa [F] using h i.succ
    · intro i l;apply Subtype.ext;simpa [F] using d _ (Fin.succ_lt_succ_iff.mpr l)
    · intro i t a b e;exact k i t a.succ b.succ (by simpa [F] using e)
    intro i t l a e;exact r i t l a.succ (by simpa [F] using e)

theorem tail_gap [WellFoundedLT X] [Countable X] (T : Static (· < ·) ((· < ·) : X → X → Prop))
    (xp : x < T.p) : typein ((· < ·) : X → X → Prop) x + R four < typein ((· < ·) : X → X → Prop) T.p := by
  let S := above T xp
  have g := first_gap S
  refine (add_lt_add_right g _).trans_le ?_
  rw [←type_subrel,←type_subrel,←type_sum_lex,←type_subrel]
  let f : {a : X // a < x} ⊕ {b : Set.Ioi x // b < S.p} → {a : X // a < T.p} :=
    Sum.elim (fun a => ⟨a.val,a.property.trans xp⟩) (fun b => ⟨b.val.val,b.property⟩)
  refine (RelEmbedding.ofMonotone f ?_).ordinal_type_le
  intro a b l
  cases l with
  | inl l | inr l => exact l
  | sep a b => exact a.property.trans b.val.property

theorem model_double {Z : Type} {R' : Z → Z → Prop} [w : IsWellOrder Z R'] [Countable Z]
    (T : Static (· < ·) R') : R four + R four < typein R' T.p := by
  letI o := IsWellOrder.linearOrder R'
  letI wf : WellFoundedLT Z := ⟨w.wf⟩
  obtain ⟨x,h⟩ := typein_surj R' ((first_gap T).trans (typein_lt_type _ _))
  exact (congrArg (· + R four) h.symm).trans_lt (tail_gap T ((typein_lt_typein _).mp (h.trans_lt (first_gap T))))

theorem double : R four + R four < Tower.rank 1 := by
  letI : IsWellOrder ℕ (Fair.Lt (· < ·)) := Tower.wo 1
  exact (model_double (Fair.witness (· < ·))).trans (typein_lt_type _ _)
theorem four_facts : ω < R four ∧ IsPrincipal (· + ·) (R four) ∧ IsPrincipal (· * ·) (R four) := by
  rw [YNext.one]
  have fixed := seed_fixed (s:=1) (by decide)
  have lo : 1 < seedRank 2 := (Order.one_le_iff_ne_zero.mpr
    (bot_le.trans_lt (seedRank_strict (show 0 < 1 by decide))).ne').trans_lt
      (seedRank_strict (by decide))
  have a := isPrincipal_add_omega0_opow (seedRank 2)
  have m := isPrincipal_mul_omega0_opow_opow (seedRank 2)
  rw [fixed] at a
  rw [fixed,fixed] at m
  exact ⟨(opow_one ω).symm.trans_lt (((isNormal_opow one_lt_omega0).strictMono lo).trans_eq fixed),a,m⟩

#print axioms tail_gap
#print axioms double
#print axioms four_facts
end
end OrdinalBridge.TbmsLower.Higher.Multi.R5Tbms
