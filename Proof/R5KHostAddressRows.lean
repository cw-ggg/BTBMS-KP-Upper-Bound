import R5KHostAddressLabels

/-! 每个有效标签的整块都有原行。原关系先比标签，同签时直接读位化程序。 -/
set_option autoImplicit false
noncomputable section
namespace R5KHostAddress
open Ordinal OneY.PairPTO OneY.PairPTO.ACA Calibration OmegaY.PTO.Gap
open R5KFullRoute R5KFairOrdinary R5KUniformSource
open scoped Ordinal Classical

abbrev Chosen := {x : Row host // Approved (key x.val)}
abbrev prior := Subrel (Prior host) (fun x => Approved (key x.val))
abbrev label (x : Chosen) := key x.val.val
abbrev row (x : Chosen) := x.val.val.unpair.2

def put {a : ℕ} (h : Approved a) (i : ℕ) : Chosen :=
  ⟨⟨Nat.pair a i,(link.agree _).mpr (by simpa [Live,key] using h.1)⟩,by simpa [key] using h⟩

@[simp] theorem put_label {a : ℕ} (h : Approved a) (i : ℕ) : label (put h i) = a := by
  simp [label,put,key]
@[simp] theorem put_row {a : ℕ} (h : Approved a) (i : ℕ) : row (put h i) = i := by simp [row,put]

theorem lex (x y : Chosen) : prior x y ↔ label x < label y ∨
    label x = label y ∧ standard (label x).unpair.2 (row x) (row y) := by
  change standard R5KSeedSource.lex x.val.val y.val.val ↔ _
  rw [R5KSeedSource.lex_iff RawModel.standardModel]
  apply or_congr Iff.rfl
  obtain ⟨T,e,_⟩ := valid _ x.property.1
  let a := (label x).unpair.1
  have u : R5KSeedSource.tag a T.index = label x := by
    rw [R5KSeedSource.tag,e]; exact Nat.pair_unpair _
  by_cases l : label x = label y
  · have f := (R5KSeedSource.std_domain T a _).mpr (show key x.val.val = _ from u.symm)
    have g := (R5KSeedSource.std_domain T a _).mpr (show key y.val.val = _ from l.symm.trans u.symm)
    rw [and_iff_right l,← e,standard_order]
    exact R5KSeedSource.std_edge T a f g
  have t := R5KSeedSource.edge RawModel.standardModel (label x) (label y) (row x) (row y)
  change standard R5KSeedSource.relation (Nat.pair _ _) (Nat.pair _ _) ↔ _ at t
  simp only [label,key,row,Nat.pair_unpair] at t
  exact iff_of_false (fun z => l (t.mp z).1) (fun z => l z.1)

def copy {T : Presentation} {n : ℕ} (k : NoSearch T.index) (h : Approved (stamp n T.index)) :
    T.lt ↪r prior where
  toFun := put h
  inj' := fun _ _ e => by simpa using congrArg row e
  map_rel_iff' := by
    intro x y
    change prior (put h x) (put h y) ↔ T.lt x y
    rw [lex,put_label,put_label,put_row,put_row]
    simp [stamp,R5KSeedSource.tag,bitRelation _ k,standard_order]

abbrev localChart (x : Chosen) := guide x.property.2
abbrev loc (x : Chosen) := (localChart x).chart.loc (row x)

theorem inside_block (x y : Chosen) (e : label x = label y) (h : prior x y) : loc x < loc y := by
  have v := ((lex x y).mp h).resolve_left e.not_lt
  have same (a b : ℕ) (f : Eligible a) (g : Eligible b) (l : a = b)
      (t : standard a (row x) (row y)) :
      (guide f).chart.loc (row x) < (guide g).chart.loc (row y) := by
    subst b; exact (guide f).chart.asc t
  exact same _ _ _ _ (congrArg (fun n : ℕ => n.unpair.2) e) v.2

end R5KHostAddress
