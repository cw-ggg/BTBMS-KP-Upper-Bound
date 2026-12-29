import R5KClosureReviewCode

/-! 每一层都含底序分支及每个较早层的分支。 -/
set_option autoImplicit false
namespace R5KClosureReview
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA Geo R5KClosure
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop}

/-- 各分支只在同一标签内比较。 -/
def branch (R : RawModel W) (b c s : N → N → Prop) (k x y : N) :=
  R.left x = R.left y ∧ ((R.left x = k ∧ b (R.right x) (R.right y)) ∨
    (R.left x ≠ k ∧ c (R.left x) k ∧ s x y))

theorem branch_ti (R : RawModel W) {b c s : N → N → Prop} {k : N}
    (base : TI R.M b) (prev : ∀ j, c j k → TI R.M (fun x y => s (R.pair j x) (R.pair j y))) :
    TI R.M (branch R b c s k) := by
  intro Y d prog z
  suffices ∀ j x, Y (R.pair j x) by simpa only [R.pair_unpair] using this (R.left z) (R.right z)
  intro j
  have a : Ad R.M (fun i => Y (R.pair j i)) := by rw [R.p];exact d.subst ((R.M.K j).pair R.M.idFn)
  by_cases h : j = k
  · apply base _ a
    intro x ih
    apply prog
    intro y l
    rw [branch,R.left_pair,R.right_pair] at l
    have f := l.1.trans h
    rw [← R.pair_unpair y,l.1]
    exact ih _ (l.2.resolve_right fun v => v.1 f).2
  by_cases l : c j k
  · apply prev j l _ a
    intro x ih
    apply prog
    intro y u
    rw [branch,R.left_pair] at u
    have v := (u.2.resolve_left fun v => h (u.1.symm.trans v.1)).2.2
    rw [← R.pair_unpair y,u.1] at v ⊢
    exact ih _ v
  intro x
  apply prog
  intro y u
  rw [branch,R.left_pair] at u
  rcases u with ⟨e,v|v⟩
  · exact (h (e.symm.trans v.1)).elim
  exact (l (e ▸ v.2.1)).elim

variable (B C : Presentation)

theorem total_pair (k x y : ℕ) : total B C (Nat.pair k x) (Nat.pair k y) ↔ line B C k x y := by
  simp [total,lab,val]

theorem edge_sound (k a b : ℕ) (h : edges B C k a b) :
    branch RawModel.standardModel B.lt C.lt (total B C) k (lab a) (lab b) := by
  rcases h with ⟨e,h|h⟩
  · have v := sound B _ _ h.2
    simp only [pack,lab,Nat.unpair_pair] at v
    exact ⟨e,.inl ⟨h.1,v⟩⟩
  exact ⟨e,.inr ⟨h.1,h.2.1,.inr ⟨e,h.2.2⟩⟩⟩

set_option maxHeartbeats 900000 in
theorem descend (k x i : ℕ) : Laws.Desc RawModel.standardModel (ok B C k)
    (branch RawModel.standardModel B.lt C.lt (total B C) k) x i :=
  by
    unfold Laws.Desc
    rw [show RawModel.standardModel.S = (fun j : ℕ => j+1) from rfl,
      show RawModel.standardModel.left = lab from rfl]
    exact fun v l => edge_sound B C k _ _ ((ok_iff B C k x).mp v i l)

instance ordered (k : ℕ) : IsWellOrder ℕ (line B C k) := by
  induction k using C.wo.wf.induction with
  | h k ih =>
    let R := RawModel.standardModel
    have base : TI R.M B.lt := fun _ _ f x => B.wo.wf.induction x f
    have t := branch_ti R (c:=C.lt) (s:=total B C) (k:=k) base (by
      intro j l
      change TI R.M (fun x y => total B C (Nat.pair j x) (Nat.pair j y))
      simp only [total_pair]
      exact fun _ _ f x => (ih j l).wf.induction x f)
    have a : TI R.M (line B C k) := kb_induction R (p:=ok B C k) trivial
      (fun x hx i => descend B C k x i hx) t
    letI := GuardKB.strict (ok B C k) len digit
    exact {wf := ⟨a (Acc (line B C k)) trivial Acc.intro⟩}

instance sum_order : IsWellOrder ℕ (total B C) where
  wf := by
    have a (k : ℕ) : ∀ i, Acc (total B C) (Nat.pair k i) := by
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro i
        induction i using (ordered B C k).wf.induction with
        | h i prev =>
          constructor
          intro x l
          simp only [total,lab,val,Nat.unpair_pair] at l
          rw [← Nat.pair_unpair x]
          rcases l with b|⟨b,c⟩
          · exact ih _ b _
          rw [b] at c ⊢
          exact prev _ c
    exact ⟨fun x => by simpa using a x.unpair.1 x.unpair.2⟩
  trichotomous x y a b := by
    have e := Nat.le_antisymm (Nat.le_of_not_gt fun l => b (.inl l))
      (Nat.le_of_not_gt fun l => a (.inl l))
    have f := (ordered B C (lab x)).trichotomous x.unpair.2 y.unpair.2
      (fun l => a (.inr ⟨e,l⟩)) (fun l => b (.inr ⟨e.symm,by rwa [←e]⟩))
    simpa using congrArg (fun t : ℕ × ℕ => Nat.pair t.1 t.2)
      (show x.unpair = y.unpair from Prod.ext e f)

def program (c : PrimrecRel C.lt) : Presentation := Presentation.family (fun _ => total B C)
  ((total_pr B C c).comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  (fun _ => sum_order B C) 0

theorem primitive (c : PrimrecRel C.lt) : NoSearch (program B C c).index := Presentation.family_noSearch _ _ _ _

def block (n : ℕ) : line B C n ↪r total B C where
  toFun := Nat.pair n
  inj' := by intro x y e;simpa using congrArg Nat.unpair e
  map_rel_iff' := by
    intro x y
    change total B C (Nat.pair n x) (Nat.pair n y) ↔ _
    simp [total,lab,val]

end
end R5KClosureReview
