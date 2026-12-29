import R5KFairMobileSource
import Mathlib.SetTheory.ZFC.Ordinal
set_option autoImplicit false
noncomputable section
namespace R5KNewBase
open Function OneY.PairPTO.ACA.Second
open R5KFairOrdinal (Z img)
open scoped Ordinal Cardinal

def natZ (i : ℕ) : Z := (i : Ordinal).toZFSet
def small : Z := Ordinal.omega0.toZFSet
def large : Z := (Ordinal.omega 1).toZFSet

theorem small_lt : small ∈ large :=
  Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_lt_omega_one

theorem omitted (g : ℕ → Z) : ∃ z ∈ large, ∀ n, g n ≠ z := by
  by_contra! h
  let I := (Ordinal.omega 1 : Ordinal.{0}).ToType
  let e : I → Ordinal.{0} := Ordinal.typein (· < ·)
  have a (i : I) : (e i).toZFSet ∈ large :=
    Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.typein_lt_self i)
  choose f t using fun i => h _ (a i)
  have j : Injective f := by
    intro x y l
    apply Ordinal.typein_injective (α := I) (· < ·)
    exact Ordinal.toZFSet_injective ((t x).symm.trans ((congrArg g l).trans (t y)))
  have c := Cardinal.mk_le_of_injective j
  rw [Cardinal.mk_nat,← Ordinal.card_type (α := I) (· < ·)] at c
  change (Ordinal.type (α := (Ordinal.omega 1 : Ordinal.{0}).ToType) (· < ·)).card ≤ _ at c
  rw [Ordinal.type_toType,Ordinal.card_omega] at c
  exact Cardinal.aleph0_lt_aleph_one.not_ge c

def pick (f : Z) (n : ℕ) := Classical.epsilon fun y => ZFSet.pair (natZ n) y ∈ f
def miss (f : Z) := Classical.choose (omitted (pick f))

abbrev Big := Z ⊕ ℕ

def largeMem : Big → Big → Prop
  | .inl x,.inl y => x ∈ y
  | .inl _,.inr _ => True
  | .inr _,.inl _ => False
  | .inr x,.inr y => R5KFairMobile.value x < R5KFairMobile.value y

noncomputable def truth (s : ℕ → Big) : Formula → Prop
  | .eq i j => s i = s j
  | .rel _ i j => largeMem (s i) (s j)
  | .neg p => ¬truth s p
  | .and p q => truth s p ∧ truth s q
  | .ex i p => ∃ x, truth (update s i x) p
  | _ => False

def witness (p : Formula) (i : ℕ) (s : ℕ → Big) : Z :=
  Classical.epsilon fun x => truth (update s i (.inl x)) p

def branch (p : Formula) (s : ℕ → Big) (x : Z) := witness p 1 (update s 0 (.inl x))

def rectangle (x y : Z) := ZFSet.range fun i : x × y => ZFSet.pair i.1.val i.2.val

inductive Term where
  | number (i : ℕ) | low | high
  | put (i : ℕ) (x s : Term)
  | point (i n : ℕ) (s : Term) | rect (x y : Term)
  | pair (x y : Term) | join (x : Term)
  | distinguish (x y : Term) | middle (x y : Term)
  | atNat (x : Term) (i : ℕ) | avoid (x : Term)
  | find (p : Formula) (i : ℕ) (s : Term)
  | filter (p : Formula) (x s : Term) | image (p : Formula) (x s : Term)
  deriving Countable

def constant (x : Z) := (x,fun _ : ℕ => (Sum.inl x : Big))
noncomputable def eval : Term → Z × (ℕ → Big)
  | .number i => constant (natZ i)
  | .low => constant small
  | .high => constant large
  | .put i x s => ((eval x).1,update (eval s).2 i (.inl (eval x).1))
  | .point i n s => (small,update (eval s).2 i (.inr n))
  | .rect x y => constant (rectangle (eval x).1 (eval y).1)
  | .pair x y => constant {(eval x).1,(eval y).1}
  | .join x => constant (ZFSet.sUnion (eval x).1)
  | .distinguish x y => constant (Classical.epsilon fun t => ¬(t ∈ (eval x).1 ↔ t ∈ (eval y).1))
  | .middle x y => constant (Classical.epsilon fun t => t ∈ (eval x).1 ∧ (eval y).1 ∈ t)
  | .atNat x i => constant (pick (eval x).1 i)
  | .avoid x => constant (miss (eval x).1)
  | .find p i s => constant (witness p i (eval s).2)
  | .filter p x s => constant (ZFSet.sep (fun z => truth (update (eval s).2 0 (.inl z)) p) (eval x).1)
  | .image p x s => constant (img (branch p (eval s).2) (eval x).1)

def val (x : Term) := (eval x).1
def D := Set.range val

theorem nat_inj : Injective natZ := fun _ _ e => Nat.cast_injective (R := Ordinal)
  (Ordinal.toZFSet_injective e)

def enumeration : ℕ ≃ D := by
  letI : Countable D := (Set.countable_range val).to_subtype
  letI := Encodable.ofCountable D
  letI := Infinite.of_injective (fun i => (⟨natZ i,.intro (.number i) rfl⟩ : D))
    (fun _ _ e => nat_inj (congrArg Subtype.val e))
  letI := Denumerable.ofEncodableOfInfinite D
  exact (Denumerable.eqv D).symm

def bottom : D := ⟨small,.intro .low rfl⟩
def top : D := ⟨large,.intro .high rfl⟩
open scoped Classical in
def first := enumeration.trans (Equiv.swap (enumeration 0) bottom)
open scoped Classical in
def initialTable := first.trans (Equiv.swap (first 1) top)

def digit (i : ℕ) : D := ⟨natZ i,.intro (.number i) rfl⟩
open scoped Classical in
def install (e : ℕ ≃ D) (i : ℕ) :=
  e.trans (Equiv.swap (e (R5KFairOrdinal.N i)) (digit i))

theorem installed (e : ℕ ≃ D) (i : ℕ) : (install e i (R5KFairOrdinal.N i)).val = natZ i := by
  classical
  rw [install,Equiv.trans_apply,Equiv.swap_apply_left]; rfl

theorem stays (e : ℕ ≃ D) (i j : ℕ) (h : j ≠ R5KFairOrdinal.N i) (a : (e j).val ≠ natZ i) :
    install e i j = e j := by
  classical
  exact Equiv.swap_apply_of_ne_of_ne (e.injective.ne h) (fun u => a (congrArg Subtype.val u))

theorem zero_fixed (e : ℕ ≃ D) (i : ℕ) (h : (e 0).val = small) : (install e i 0).val = small := by
  have z : 0 ≠ R5KFairOrdinal.N i := by
    intro q; have m := R5KFairOrdinal.N_mem i; rw [← q] at m
    exact R5KFairOrdinal.wf.irrefl.irrefl _ m
  rw [stays e i 0 z, h]
  rw [h,small,natZ]; exact Ordinal.toZFSet_injective.ne (Ordinal.natCast_lt_omega0 i).ne'

theorem one_fixed (e : ℕ ≃ D) (i : ℕ) (h : (e 1).val = large) : (install e i 1).val = large := by
  have z : 1 ≠ R5KFairOrdinal.N i := by
    intro q
    have m := (R5KFairOrdinal.one_iff _).mpr (.inl (R5KFairOrdinal.N_mem i))
    rw [← q] at m; exact R5KFairOrdinal.wf.irrefl.irrefl _ m
  rw [stays e i 1 z,h]
  rw [h,large,natZ]
  exact Ordinal.toZFSet_injective.ne ((Ordinal.natCast_lt_omega0 i).trans Ordinal.omega0_lt_omega_one).ne'

def table := install (install initialTable 0) 1

def dec (i : ℕ) := (table i).val
theorem inj : Injective dec := Subtype.val_injective.comp table.injective

theorem term (i : ℕ) : ∃ c, val c = dec i := (table i).property

def code (c : Term) := table.symm ⟨val c,.intro c rfl⟩
@[simp] theorem dec_code (c : Term) : dec (code c) = val c := by
  unfold code dec; rw [Equiv.apply_symm_apply]

@[simp] theorem dec_zero : dec 0 = small := by
  classical
  have e : first 0 = bottom := Equiv.swap_apply_left _ _
  have t : first 0 ≠ top := by
    rw [e]; intro h
    have r : small = large := congrArg Subtype.val h
    exact ZFSet.mem_wf.irrefl.irrefl large (r ▸ small_lt)
  apply zero_fixed; apply zero_fixed
  unfold initialTable
  rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (first.injective.ne (by decide)) t,e]; rfl

@[simp] theorem dec_one : dec 1 = large := by
  classical
  apply one_fixed; apply one_fixed
  unfold initialTable; rw [Equiv.trans_apply,Equiv.swap_apply_left]; rfl

theorem digit_zero : dec (R5KFairOrdinal.N 0) = natZ 0 := by
  have d : (install initialTable 0 (R5KFairOrdinal.N 0)).val ≠ natZ 1 := by
    rw [installed]; exact nat_inj.ne (by decide)
  unfold dec table
  rw [stays _ _ _ (R5KFairOrdinal.N_inj.ne (by decide)) d,installed]

theorem digit_one : dec (R5KFairOrdinal.N 1) = natZ 1 := installed _ _
end R5KNewBase
