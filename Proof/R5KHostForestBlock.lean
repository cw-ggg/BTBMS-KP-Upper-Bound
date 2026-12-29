import R5KHostForestCut

/-! 以同一无搜索程序在任意票据尾段实现每个无限真源序型。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace R5KHostForest
open OneY.PairPTO OneY.PairPTO.ACA Calibration OmegaY.PTO.Gap
open Ordinal R5KFullRoute R5KUniformSource R5KFairOrdinary
open scoped Classical Ordinal

abbrev O := Ordinal.{0}
variable {Q : Declared.Order} {x : O} {T : Presentation}

theorem fullSize (inf : Infinite {i // ¬inside Q i}) : Q.full.otp = ω + Q.otp := by
  letI := Q.full.wo
  letI := Q.wo
  let S : Set ℕ := {i | ¬inside Q i}
  letI : Infinite S := inf
  let f := Nat.Subtype.orderIsoOfNat S
  let r := ((· < ·) : ℕ → ℕ → Prop)
  let g : ℕ ⊕ Row Q → ℕ := Sum.elim (fun i => (f i).val) Subtype.val
  have m (i j) (h : Sum.Lex r (Prior Q) i j) : Q.full.lt (g i) (g j) := by
    cases h with
    | inl h =>
      exact .inl ⟨(f _).property,(f _).property,by rw [standard_less]; exact f.strictMono h⟩
    | inr h => exact .inr ⟨Subtype.property _,.inr h⟩
    | sep a b => exact .inr ⟨b.property,.inl (f a).property⟩
  have q := (RelEmbedding.ofMonotone g m).ordinal_type_le
  rw [type_sum_lex,show type r = ω from type_nat_lt] at q
  exact le_antisymm (R5KFairLevels.padding Q) q

theorem paddedBlock (ns : NoSearch T.index) (p : provable (Declared.ofFull T))
    (s : Slice (Declared.ofFull T) Q) :
    ∃ U : Presentation, NoSearch U.index ∧ provable (Declared.ofFull U) ∧ U.otp = Q.full.otp := by
  obtain ⟨r,_,a,b⟩ := s
  have eq : Descent.inside standard (domain T.index a.val) = inside Q := by
    funext i
    exact propext ((recognizes _ _ _).trans ((and_iff_right (show inside (Declared.ofFull T) i from
      trivial)).symm.trans (b _).symm))
  obtain ⟨c,k,run,same⟩ := compilePad ns a.val
  have e : pad T.index a.val standard = Q.full.lt := by
    change _ = Declared.padded standard Q.dom Q.rel
    change Q.rel = indexOf T.index at r
    unfold pad Declared.padded
    rw [eq,r]
  let U : Presentation := ⟨c,pad T.index a.val standard,run,e.symm ▸ Q.full.wo⟩
  letI := Q.full.wo
  letI := U.wo
  exact ⟨U,k,transfer p a.val U same,
    (type_eq.mpr ⟨⟨Equiv.refl _,fun {i j} => by change Q.full.lt i j ↔ pad T.index a.val standard i j; rw [e]⟩⟩)⟩

theorem plentiful (s : Slice (Declared.ofFull T) Q) (u : Q.otp + ω < T.otp) :
    Infinite {i // ¬inside Q i} := by
  letI := T.wo
  letI := Q.wo
  choose f h using fun n : ℕ => typein_surj T.lt
    ((add_lt_add_right (natCast_lt_omega0 n) Q.otp).trans u)
  have inj : Function.Injective f := by
    intro i j l
    exact Nat.cast_injective (R:=O) ((isNormal_add_right Q.otp).strictMono.injective
      ((h i).symm.trans ((congrArg (typein T.lt) l).trans (h j))))
  obtain ⟨r,_,a,b⟩ := s
  let g : InitialSeg (Prior Q) T.lt := {
    toFun := Subtype.val
    inj' := Subtype.val_injective
    map_rel_iff' := by
      intro i j
      change T.lt _ _ ↔ standard Q.rel _ _
      rw [r]; exact (congrFun (congrFun (standard_order T) i.val) j.val).to_iff.symm
    mem_range_of_rel' := by
      intro i j l
      have d := ((b _).mp i.property).2
      change standard (indexOf T.index) _ _ at d
      rw [standard_order] at d
      exact ⟨⟨j,(b _).mpr ⟨trivial,by change standard (indexOf T.index) _ _; rw [standard_order]; exact _root_.trans l d⟩⟩,rfl⟩ }
  have outside (n : ℕ) : ¬inside Q (f n) := by
    intro z
    have l : typein T.lt (f n) < Q.otp := (typein_apply g ⟨f n,z⟩).trans_lt (typein_lt_type _ _)
    exact l.not_ge (le_self_add.trans_eq (h n).symm)
  exact Infinite.of_injective (fun n => (⟨f n,outside n⟩ : {i // ¬inside Q i}))
    (fun _ _ t => inj (congrArg Subtype.val t))

theorem exactProgram (lo : ω ≤ x) (hi : x < κ) :
    ∃ T : Presentation, NoSearch T.index ∧ provable (Declared.ofFull T) ∧ T.otp = x := by
  obtain ⟨P,t,e⟩ := source_iff.mpr hi
  obtain ⟨T,k,p,u⟩ := R5KClosure.witness P t.1
  rw [e] at u
  have v := epsilonAbove_lt x
  have a := isPrincipal_add_omega0_opow (epsilonAbove x)
  rw [epsilonAbove_fixed] at a
  have b := (Ordinal.sub_le_self x ω).trans_lt v
  obtain ⟨Q,s,l⟩ := slice p ((b.trans u).trans_le (Declared.full_le _))
  obtain ⟨U,m,q,w⟩ := paddedBlock k p s
  have many := plentiful s (by rw [l]; exact (a b (lo.trans_lt v)).trans u)
  rw [fullSize many,l,Ordinal.add_sub_cancel_of_le lo] at w
  exact ⟨U,m,q,w⟩

end R5KHostForest
