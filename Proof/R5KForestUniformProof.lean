import R5KForestUniformLift

/-! 不要求模型判定读数最终是否改变。先对主键再对自然数纤维作归纳。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace R5KForestUniform
open OneY.PairPTO OneY.PairPTO.ACA Calibration Second Geo OmegaY.PTO Gap
open Thin Reduct GapStudy.Separation Ordinal R5KFullRoute R5KUniformSource
open Nat.Partrec (Code)
open scoped Classical Ordinal

variable {N : Type} {W : ℕ → N → N → Prop} {T U : Presentation}

theorem pull_ind [Nonempty N] {D : (N → Prop) → Prop} (m : ModelOf paBase W D)
    {u r : ℕ} (c : Code) (k : NoSearch c) (n : ℕ)
    (same : ∀ [LinearOrder N] [Zero N] (R : RawModel W), W u = Pull c k n r R)
    (ind : Descent.OnDomain W D none r) : Descent.OnDomain W D none u := by
  intro Y hy prog x _
  obtain ⟨O,ord,z,s,pred,_⟩ := m.pa
  obtain ⟨o,zero,R,eq⟩ := RawModel.of_raw O ord z s pred (m.ti_with hy)
  let f i := reader c k R (R.pair (R5KSeedSource.num R n) i)
  have fn : Fn R.M f := by
    refine R.M.graph (u:=f) ?_
    intro a b ha hb
    have v : Fn R.M (fun i => R.pair (R5KSeedSource.num R n) (a i)) := by
      rw [R.p]; exact (R.M.K _).pair ha
    exact (R.run_def c v hb).of_eq fun i => (R.run_iff (R.total c k _).choose_spec).trans eq_comm
  have b : Ad R.M Y := by rw [Ad,eq]; exact Definable.predicate _ _
  have e : Ad R.M (fun j => ∀ i, f i = j → Y i) :=
    R.M.all (p:=fun j i => f i = j → Y i) (fun g h => ((fn.comp h).eq g).imp (b.subst h))
  rw [Ad,eq] at e
  suffices ∀ j i, f i = j → Y i from this (f x) x rfl
  refine fun j => ind _ (m.closed hy e) ?_ j trivial
  intro a _ ih
  have v := (fn.eq (R.M.K a)).imp b
  rw [Ad,eq] at v
  refine m.ti _ (m.closed hy v) ?_
  intro i lo h
  apply prog i trivial
  intro y _ l
  rw [same R] at l
  change W r (f y) (f i) ∨ f y = f i ∧ W lessIndex y i at l
  rw [h] at l
  exact l.elim (fun t => ih _ trivial t y rfl) (fun t => lo y t.2 t.1)

theorem linear {r s : N → N → Prop} (p : IsStrictTotalOrder N r) (q : IsStrictTotalOrder N s)
    (f : N → N) : IsStrictTotalOrder N (refineBy r s f) where
  irrefl i t := t.elim (p.irrefl _) (fun e => q.irrefl i e.2)
  trichotomous i j u v := by
    have t := p.trichotomous (f i) (f j) (fun l => u (.inl l)) (fun l => v (.inl l))
    exact q.trichotomous i j (fun l => u (.inr ⟨t,l⟩)) (fun l => v (.inr ⟨t.symm,l⟩))
  trans i j k a b := by
    rcases a with a|⟨e,a⟩ <;> rcases b with b|⟨g,b⟩
    · exact .inl (p.trans _ _ _ a b)
    · exact .inl (g ▸ a)
    · exact .inl (e.symm ▸ b)
    exact .inr ⟨e.trans g,q.trans _ _ _ a b⟩

theorem pull_proof (p : provable (Declared.ofFull T)) (c : Code) (k : NoSearch c) (n : ℕ)
    (same : ∀ {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W),
      W (indexOf U.index) = Pull c k n (indexOf T.index) R) : provable (Declared.ofFull U) := by
  unfold provable at p ⊢
  rw [Schema.same_wo,Bare.proof_iff (fun _ h => Schema.marked_first h)] at p ⊢
  intro V _ R hyp
  obtain ⟨M,_⟩ := (Bare.plus_models 1).mp (Schema.blocks hyp 0)
  let H := M.toHeadData
  obtain ⟨_,g⟩ := Bare.named H
  letI : Nonempty (Num R) := g.frame.sorts.num
  have m := Bare.Reglue.arithmetic H
  obtain ⟨l,i⟩ := (Bare.valid_wo H _).mp (p R hyp)
  obtain ⟨O,ord,z,s,pred,_⟩ := m.pa
  obtain ⟨_,hy⟩ := m.existsSet
  obtain ⟨o,zero,S,_⟩ := RawModel.of_raw O ord z s pred (m.ti_with hy)
  let J := Eliminate.relation H
  have jt : IsStrictTotalOrder _ (J (indexOf T.index)) := {
    irrefl := fun x => l.irrefl ⟨x,trivial⟩
    trans := fun x y z => l.trans ⟨x,trivial⟩ ⟨y,trivial⟩ ⟨z,trivial⟩
    trichotomous := fun x y h b => congrArg Subtype.val (l.trichotomous ⟨x,trivial⟩ ⟨y,trivial⟩ h b) }
  have v : IsStrictTotalOrder _ (J (indexOf U.index)) := by
    rw [show J (indexOf U.index) = _ from same S]
    exact linear jt ord _
  apply (Bare.valid_wo H _).mpr
  exact ⟨{ irrefl := fun x => v.irrefl x.val
           trans := fun x y z => v.trans x.val y.val z.val
           trichotomous := fun x y u w => Subtype.ext (v.trichotomous x.val y.val u w) },
    pull_ind m c k n (fun S => same S) i⟩

end R5KForestUniform
