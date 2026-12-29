import R5KBandsForceCut
set_option autoImplicit false
noncomputable section
namespace R5KBandsForce
open OmegaY.PTO OmegaY.PTO.Gap OmegaY.PTO.Gap.Comp OmegaY.PTO.Gap.Comp.Setup
open R5KFairCompile (D OrderD Inc)
open R5KLowerGap (Valuation)
open Ordinal
variable {Q R : Declared.Order} {o : OrderD} {e : ℕ → ℕ} {σ ρ : Valuation}

structure Reading (o : OrderD) (e : ℕ → ℕ) (ρ σ : Valuation) : Prop where
  main : ∀ i, σ (e i) = ρ i
  cover : ∀ x, ∃ n, σ n = Inc o x

structure Codes (Q R : Declared.Order) (e : ℕ → ℕ) : Prop where
  mono : ∀ i j, Q.full.lt i j → R.full.lt (e i) (e j)
  onto : ∀ i x, ¬R.full.lt (e i) x → ∃ j, e j = x

theorem Codes.localAt (c : Codes Q R e) (i : ℕ) : Local Q R e i := by
  intro x h
  obtain ⟨j,rfl⟩ := c.onto i x h
  exact ⟨j,rfl,fun y => c.mono y j⟩

structure Room (Q R : Declared.Order) (e : ℕ → ℕ) : Prop extends Codes Q R e where
  read : ∀ o ρ, ∃ σ, Reading o e ρ σ

theorem room (l : Q.full.otp + omega0 ≤ R.full.otp) : ∃ e, Room Q R e := by
  letI := Q.full.wo
  letI := R.full.wo
  have sm : Q.full.otp ≤ R.full.otp := le_self_add.trans l
  choose e eq using fun i => typein_surj R.full.lt ((typein_lt_type Q.full.lt i).trans_le sm)
  have inj : Function.Injective e := by
    intro i j h
    apply (typein_inj Q.full.lt).mp
    rw [← eq i,← eq j,h]
  refine ⟨e,⟨⟨?_,?_⟩,?_⟩⟩
  · intro i j h
    apply (typein_lt_typein _).mp
    rw [eq i,eq j]; exact (typein_lt_typein _).mpr h
  · intro i x h
    have a := (typein_le_typein R.full.lt).mpr h
    rw [eq] at a
    obtain ⟨j,t⟩ := typein_surj Q.full.lt (a.trans_lt (typein_lt_type _ i))
    exact ⟨j,(typein_inj _).mp ((eq j).trans t)⟩
  intro o ρ
  letI : Countable R5KLowerRestart.FairRun.X := Function.Injective.countable
    (f:=fun x : R5KLowerRestart.FairRun.X => (x.born,x.original))
    (fun _ _ h => R5KLowerRestart.Route.Name.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2)
  obtain ⟨g,hg⟩ := Countable.exists_injective_nat D
  choose f hf using fun x => typein_surj R.full.lt
    (((isNormal_add_right Q.full.otp).strictMono (natCast_lt_omega0 (g x))).trans_le l)
  have fi : Function.Injective f := by
    intro x y h
    exact hg (Nat.cast_injective (R:=Ordinal) ((isNormal_add_right Q.full.otp).strictMono.injective
      (((hf x).symm.trans (congrArg _ h)).trans (hf y))))
  have dis (i x) : e i ≠ f x := by
    intro h
    have m := (eq i).symm.trans ((congrArg _ h).trans (hf x))
    exact (typein_lt_type Q.full.lt i).not_ge (le_self_add.trans_eq m.symm)
  refine ⟨Function.extend f (Inc o) (Function.extend e ρ (fun _ => 0)),?_,?_⟩
  · intro i
    rw [Function.extend_apply' _ _ _ (by rintro ⟨x,a⟩; exact dis i x a.symm),inj.extend_apply]
  exact fun x => ⟨f x,fi.extend_apply _ _ _⟩

def asks (σ : Valuation) (i j : ℕ) := σ i < σ j

theorem loses (h : Reading o e ρ σ) {x : D} {s : Set ℕ} :
    ¬Answer (asks σ) x s ↔ ∀ i ∈ s, Inc o x < σ i := by
  letI := o
  have inc : StrictMono (Inc o) := fun _ _ l => (typein_lt_typein _).mpr l
  constructor
  · intro no i m
    by_contra! le
    apply no
    clear no
    induction x using o.wf.induction generalizing i s with
    | h x ih =>
      apply Answer.ask i m
      intro y l
      have t : σ y < Inc o x := lt_of_lt_of_le l le
      obtain ⟨z,a⟩ := typein_surj ((· < ·) : D → D → Prop) (t.trans (typein_lt_type _ x))
      have b : z < x := inc.lt_iff_lt.mp (a.trans_lt t)
      exact ⟨z,b,ih z b y (Set.mem_insert _ _) a.ge⟩
  intro all a
  induction a with
  | @node x s i m g l _ ih =>
    obtain ⟨j,b⟩ := h.cover x
    have t : asks σ j i := b.trans_lt (all i m)
    apply ih j t
    intro k mk
    rcases Set.mem_insert_iff.mp mk with rfl|u
    · exact (inc (l _ t)).trans_eq b.symm
    exact (inc (l _ t)).trans (all _ u)
end R5KBandsForce
