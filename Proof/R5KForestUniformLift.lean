import R5KHostForest

/-! 把任意本原递归读数作为原程序的主键，行号打破平局。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace R5KForestUniform
open OneY.PairPTO OneY.PairPTO.ACA Calibration Second Geo OmegaY.PTO Gap
open Thin Reduct GapStudy.Separation Ordinal R5KFullRoute R5KUniformSource
open Nat.Partrec (Code)
open scoped Classical Ordinal

variable {N : Type} {W : ℕ → N → N → Prop} {T U : Presentation}

def refineBy (r s : N → N → Prop) (f : N → N) (i j : N) :=
  r (f i) (f j) ∨ f i = f j ∧ s i j

def into (r s : N → N → Prop) (f : N → N) : refineBy r s f ↪r Prod.Lex r s where
  toFun i := (f i,i)
  inj' _ _ h := congrArg Prod.snd h
  map_rel_iff' := by
    intro i j
    change Prod.Lex r s (f i,i) (f j,j) ↔ _
    unfold refineBy
    generalize f i = a, f j = b
    constructor
    · intro h
      cases h with
      | left _ _ l => exact .inl l
      | right _ l => exact .inr ⟨rfl,l⟩
    rintro (l|⟨rfl,l⟩)
    · exact .left _ _ l
    exact .right _ l

abbrev refined (T : Presentation) (f : ℕ → ℕ) := refineBy T.lt (· < ·) f

theorem ordered (T : Presentation) (f : ℕ → ℕ) : IsWellOrder ℕ (refined T f) := by
  letI := T.wo
  exact (into _ _ _).isWellOrder

abbrev reader (c : Code) (h : NoSearch c) : Raw.Func := fun R x => (R.total c h x).choose

theorem reader_pr (c : Code) (h : NoSearch c) : Raw.PR (reader c h) :=
  ⟨c,h,fun R x => (R.total c h x).choose_spec⟩

def Pull [LinearOrder N] [Zero N] (c : Code) (h : NoSearch c) (n : ℕ) (r : ℕ) (R : RawModel W) :=
  refineBy (W r) (W lessIndex) (fun i => reader c h R (R.pair (R5KSeedSource.num R n) i))

theorem compile (h : NoSearch T.index) (c : Code) (k : NoSearch c) :
    ∃ d : Code, NoSearch d ∧ ∀ n : ℕ,
      (∀ {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W),
        W (indexOf (d.curry n)) = Pull c k n (indexOf T.index) R) ∧
      ∀ i j, (d.curry n).eval (Nat.pair i j) = Part.some (if
        Pull c k n (indexOf T.index) RawModel.standardModel i j then 1 else 0) := by
  let w := Raw.PR.id.left
  let l := Raw.PR.id.right.left
  let r := Raw.PR.id.right.right
  let a := (reader_pr c k).comp (w.pair l)
  let b := (reader_pr c k).comp (w.pair r)
  obtain ⟨d,p,v⟩ := (a.rel b h).or ((a.eq b).and (l.rel r Raw.order_noSearch))
  have ok {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W) (n : ℕ)
      (i j : N) : R.run ((Raw.bit d).curry n) (R.pair i j) R.one ↔ Pull c k n (indexOf T.index) R i j := by
    rw [Code.curry,R.comp_eval (R.pair_eval (R5KSeedSource.constant R n _) (R5KSeedSource.identity_run R _))]
    simp only [R.bit_iff d p,v,R.left_pair,R.right_pair]
    rfl
  refine ⟨Raw.bit d,Raw.bit_noSearch p,fun n => ⟨fun R => funext fun i => funext fun j =>
    propext ((R.test _ _ _).trans (ok R n i j)),?_⟩⟩
  intro i j
  let R := RawModel.standardModel
  apply Part.eq_some_iff.mpr
  split
  · exact (ok R n i j).mpr (by assumption)
  rename_i neg
  have b := R.comp_eval (c:=Raw.bit d) (y:=R.zero) (R.pair_eval (R5KSeedSource.constant R n (R.pair i j))
    (R5KSeedSource.identity_run R _))
  exact b.mpr ((R.bit_output d p _).resolve_right (fun e => neg ((ok R n i j).mp
    ((R.comp_eval (R.pair_eval (R5KSeedSource.constant R n _) (R5KSeedSource.identity_run R _))).mpr e))))

end R5KForestUniform
