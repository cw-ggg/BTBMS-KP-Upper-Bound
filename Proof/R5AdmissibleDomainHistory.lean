import R5AdmissibleDomainOrder
import R4ForestK
import IBLPHistory.NoSearch

/-! Section 8 uses a seed index and a finite list of genuine steps.
Only the evaluator and its range theorem are shared with the Q_B development. -/
set_option autoImplicit false
namespace R5AdmissibleDomain
open BTBMS
open R4Forest.Histories (value represented)
open GapStudy.ThreeSort.Arithmetic.Primitive
open Nat.Partrec (Code)

/-- Both histories must return a forest. On failure the comparison is false. -/
def weak (i j : ℕ) := ∃ x y, value i = some x ∧ value j = some y ∧ x ≤ y

def prior (i j : ℕ) := weak i j ∧ ¬weak j i

def domain (m i : ℕ) := ∃ x, value i = some x ∧ x ≤ seed m ∧ ∀ j < i, value j ≠ some x

def zeroStep (m : ℕ) := Encodable.encode (m, ([] : List ℕ))

theorem zeroStep_value (m : ℕ) : value (zeroStep m) = some (seed m) := by
  simp [value,zeroStep]

theorem weak_iff {i j : ℕ} {x y : Forest} (hi : value i = some x) (hj : value j = some y) :
    weak i j ↔ x ≤ y := by simp [weak,hi,hj]

theorem prior_iff {i j : ℕ} {x y : Forest} (hi : value i = some x) (hj : value j = some y) :
    prior i j ↔ x < y := by rw [prior,weak_iff hi hj,weak_iff hj hi,lt_iff_le_not_ge]

theorem bounded (m i : ℕ) : domain m i ↔
    weak i (zeroStep m) ∧ ∀ j < i, ¬(weak j i ∧ weak i j) := by
  constructor
  · rintro ⟨x,hi,le,first⟩
    refine ⟨(weak_iff hi (zeroStep_value m)).mpr le,?_⟩
    rintro j l ⟨a,b⟩
    have ⟨y,_,hj,_,_⟩ := a
    have eq := le_antisymm ((weak_iff hj hi).mp a) ((weak_iff hi hj).mp b)
    exact first j l (eq ▸ hj)
  · rintro ⟨⟨x,y,hi,hj,le⟩,first⟩
    have eq := Option.some.inj (hj.symm.trans (zeroStep_value m))
    refine ⟨x,hi,le.trans_eq eq,fun j l h => first j l ?_⟩
    exact ⟨(weak_iff h hi).mpr le_rfl,(weak_iff hi h).mpr le_rfl⟩

/-- The minimum is global, taken before the endpoint test. -/
def code (x : BTBMS.Std) := Nat.find ((represented x.val).mp x.property)

theorem value_code (x : BTBMS.Std) : value (code x) = some x.val :=
  Nat.find_spec ((represented x.val).mp x.property)

theorem code_injective : Function.Injective code := by
  intro x y h
  exact Subtype.ext (Option.some.inj ((value_code x).symm.trans
    ((congrArg value h).trans (value_code y))))

theorem domain_iff (m i : ℕ) : domain m i ↔ ∃ x : Closed m, code (inclusion m x) = i := by
  constructor
  · rintro ⟨x,h,le,first⟩
    let a : Closed m := ⟨x,(represented x).mpr ⟨i,h⟩,le⟩
    exact ⟨a,le_antisymm (Nat.find_min' _ h) (not_lt.mp fun l => first _ l (value_code _))⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,value_code _,x.property.2,fun _ => Nat.find_min _⟩

abbrev Carrier (m : ℕ) := {i // domain m i}
def earlier (m : ℕ) (x y : Carrier m) := prior x.val y.val

noncomputable def iso (m : ℕ) : RelIso (α := Closed m) (· < ·) (earlier m) where
  toEquiv := Equiv.ofBijective (fun x => ⟨code (inclusion m x), (domain_iff _ _).mpr ⟨x,rfl⟩⟩)
    ⟨fun _ _ e => (inclusion m).injective (code_injective (congrArg Subtype.val e)), by
      intro i
      obtain ⟨x,h⟩ := (domain_iff m i.val).mp i.property
      exact ⟨x,Subtype.ext h⟩⟩
  map_rel_iff' := fun {x y} => prior_iff (value_code (inclusion m x)) (value_code (inclusion m y))

theorem history_pr (p : PrimrecRel weak) (m : ℕ) :
    PrimrecPred (domain m) ∧ PrimrecRel prior := by
  have eq : PrimrecRel (fun j i => weak j i ∧ weak i j) := PrimrecPred.and p p.swap
  exact ⟨((p.comp Primrec.id (Primrec.const (zeroStep m))).and
    (eq.not.forall_lt.comp Primrec.id Primrec.id)).of_eq fun i => (bounded m i).symm,
    PrimrecPred.and p p.swap.not⟩

/-- Neither a proof in a theory nor an external well-order is part of this specification. -/
structure Tests (m : ℕ) where
  d : Code
  r : Code
  domain_test : Decision d (fun i _ => domain m i)
  prior_test : Decision r prior

private theorem decision_pr {c : Code} {R : ℕ → ℕ → Prop} (h : Decision c R) :
    PrimrecRel R := by
  obtain ⟨f,p,b⟩ := GapStudy.History.eval_pr c h.1
  have t : Primrec (fun z : ℕ × ℕ => f (Nat.pair z.1 z.2)) :=
    (Primrec.nat_iff.mpr p).comp (Primrec₂.natPair.comp Primrec.fst Primrec.snd)
  apply (Primrec.eq.comp t (Primrec.const 1)).of_eq
  rintro ⟨x,y⟩
  have e := Part.some_inj.mp ((b (Nat.pair x y)).symm.trans (h.2 x y))
  change f (Nat.pair x y) = 1 ↔ R x y
  rw [e]
  by_cases r : R x y <;> simp [r]

theorem Tests.domain_pr {m : ℕ} (t : Tests m) : PrimrecPred (domain m) :=
  (decision_pr t.domain_test).comp Primrec.id Primrec.id

theorem Tests.prior_pr {m : ℕ} (t : Tests m) : PrimrecRel prior := decision_pr t.prior_test

theorem tests_exist (p : PrimrecRel weak) (m : ℕ) : Nonempty (Tests m) := by
  obtain ⟨a,b⟩ := history_pr p m
  obtain ⟨d,hd⟩ := decision_exists (L := fun i _ => domain m i) (a.comp Primrec.fst)
  obtain ⟨r,hr⟩ := decision_exists b
  exact ⟨⟨d,r,hd,hr⟩⟩

end R5AdmissibleDomain
