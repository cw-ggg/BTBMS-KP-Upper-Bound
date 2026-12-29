import R5KBandsForce
set_option autoImplicit false
noncomputable section
namespace R5KBandsForce
open OmegaY.PTO OmegaY.PTO.Gap Ordinal R5KWorlds
open R5KFairCompile (D OrderD Inc)
open R5KLowerGap (Valuation Arena J)
open R5KLowerRestart.FairRun (graph)
variable {Q R : Declared.Order} {i : ℕ}

/-- 闭初段按秩保留，另给其余标记与端点各一列空位。 -/
theorem localRoom (l : rank Q i + omega0 ≤ R.full.otp) :
    ∃ e, Local Q R e i ∧ ∀ o ρ, ∃ σ, Reading o e ρ σ := by
  classical
  letI := Q.full.wo
  letI := R.full.wo
  let a := rank Q i
  let u (n : ℕ) := a + (n : Ordinal.{0})
  have mono : StrictMono u := fun _ _ h => (isNormal_add_right a).strictMono (Nat.cast_lt.mpr h)
  have lo (n : ℕ) : a < u (n+1) := (show a = u 0 by simp [u]).trans_lt (mono (Nat.succ_pos _))
  have hi (n : ℕ) : u n < R.full.otp :=
    ((isNormal_add_right a).strictMono (natCast_lt_omega0 _)).trans_le l
  let r (j : ℕ) := if rank Q j ≤ a then rank Q j else u (2*j+1)
  have cut (j) : r j ≤ a ↔ rank Q j ≤ a := by
    unfold r; split
    · exact Iff.rfl
    next h => exact iff_of_false (lo _).not_ge h
  have small (j) : r j < R.full.otp := by
    unfold r; split
    next h => exact h.trans_lt ((lo 0).trans (hi _))
    exact hi _
  choose e eq using fun j => typein_surj R.full.lt (small j)
  have inj : Function.Injective e := by
    intro j k h
    have b : r j = r k := (eq j).symm.trans ((congrArg _ h).trans (eq k))
    by_cases c : r j ≤ a
    · have d : r k ≤ a := b ▸ c
      rw [show r j = _ from if_pos ((cut j).mp c),
        show r k = _ from if_pos ((cut k).mp d)] at b
      exact (typein_inj Q.full.lt).mp b
    have d : ¬ r k ≤ a := b ▸ c
    rw [show r j = _ from if_neg (mt (cut j).mpr c),
        show r k = _ from if_neg (mt (cut k).mpr d)] at b
    have := mono.injective b; omega
  refine ⟨e,?_,?_⟩
  · intro x h
    have w := (typein_le_typein R.full.lt).mpr h
    rw [eq,show r i = a from if_pos le_rfl] at w
    obtain ⟨j,t⟩ := typein_surj Q.full.lt (w.trans_lt (typein_lt_type Q.full.lt i))
    have c : rank Q j ≤ a := t.trans_le w
    have b : typein R.full.lt (e j) = typein R.full.lt x := by rw [eq]; exact (if_pos c).trans t
    refine ⟨j,(typein_inj _).mp b,?_⟩
    intro y p
    have z : rank Q y < rank Q j := (typein_lt_typein _).mpr p
    apply (typein_lt_typein R.full.lt).mp
    rw [eq,show r y = _ from if_pos (z.le.trans c)]; exact z.trans_eq t
  intro o ρ
  letI : Countable R5KLowerRestart.FairRun.X := Function.Injective.countable
    (f:=fun x : R5KLowerRestart.FairRun.X => (x.born,x.original))
    (fun _ _ h => R5KLowerRestart.Route.Name.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2)
  obtain ⟨g,hg⟩ := Countable.exists_injective_nat D
  choose f hf using fun x => typein_surj R.full.lt (hi (2*g x+2))
  have fi : Function.Injective f := by
    intro x y h
    have := mono.injective ((hf x).symm.trans ((congrArg _ h).trans (hf y)))
    apply hg; omega
  have dis (j x) : e j ≠ f x := by
    intro h
    have m := (eq j).symm.trans ((congrArg _ h).trans (hf x))
    unfold r at m; split at m
    next p => exact (lo _).not_ge (m.symm.trans_le p)
    have := mono.injective m; omega
  refine ⟨Function.extend f (Inc o) (Function.extend e ρ (fun _ => 0)),?_,?_⟩
  · intro j
    rw [Function.extend_apply' _ _ _ (by rintro ⟨x,b⟩; exact dis j x b.symm),inj.extend_apply]
  exact fun x => ⟨f x,fi.extend_apply _ _ _⟩

def Point (o : OrderD) (Q : Declared.Order) (i : ℕ) :=
  ∃ (W : Type) (A : Arena D W), A.Rules (Inc o) ∧
    (∀ ρ w, i ∈ A.nums w → A.losing (Inc o) ρ w → A.pay 0 w →
      A.tag ρ w true (NumF.noneLeast Q) → False) ∧
    ∀ p v : D, graph.edge (J 1) p.val v.val →
      ∃ w, A.endAt w = v ∧ A.nums w = {i} ∧ A.pay 9 w

open OmegaY.PTO.Gap.Comp

theorem localPoint {K r m : ℕ} {S : Aux.Signature K r m} (o : OrderD)
    (l : rank Q i + omega0 ≤ R.full.otp)
    (proof : Aux.Refute (Aux.theory S) (Aux.target R.full)) : Point o Q i := by
  letI := o
  obtain ⟨e,c,r⟩ := localRoom l
  choose V read using r o
  let L := max 20 (Finset.univ.sup fun i => (S.body i).shape.depth)
  have depth (j) : (S.body j).shape.depth ≤ L :=
    le_trans (Finset.le_sup (f:=fun j => (S.body j).shape.depth) (Finset.mem_univ j))
      (le_max_right _ _)
  refine ⟨_,arena o S L e V,rules S L read,?_,
    fun p v h => startOne o e V depth (le_max_left _ _) p v h i⟩
  intro ρ z m loss p bad
  have no := fill_loss (B:=z.B) (read ρ) z.w
  have pay := Board.Pay.replace (B:=z.B) p {j | Inc o z.w.b < V ρ j}
  exact close c (T:=z.B.setup (V ρ)) proof (pay.all (V ρ)) no
    ((loss i m).trans_eq ((read ρ).main i).symm) bad.1

#print axioms localPoint
end R5KBandsForce
