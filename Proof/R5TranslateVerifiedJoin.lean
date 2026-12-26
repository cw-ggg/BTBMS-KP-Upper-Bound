import R5UpperTranslationFlat

/-! 保留同一燃料和其余部件。追加任意本原递归检验或合取两个实际的头。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5TranslateVerified
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R5UpperChecker R5UpperKB.Machine
open R5UpperTranslation Encodable Denumerable
open Raw (PR PRPred Func)
open Nat.Partrec (Code)
noncomputable section
variable {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop} (R : RawModel W)
local notation "M" => RawModel.standardModel
open R5AdmissibleRoot R5UpperKB R5AdmissibleModel
open GapStudy.Separation OmegaY.PTO.Gap.Reduct
open scoped Classical
variable {c : Checker}

/-- 新检查只需在标准通过的输入上成立。 -/
structure Extra (c : Checker) where
  check : Raw.Pred
  pr : PRPred check
  valid : ∀ h, accepts c h → check M h

variable (A B : Parts c) (X Y : Extra c)

theorem pass_run (h : α) : Pass R A h ↔ Run R A.head h := by
  rw [Pass,R.test,R.pair_unpair]; rfl

theorem pass_standard (h : ℕ) : Pass M A h ↔ accepts c h :=
  (pass_run M A h).trans (run_std A.head h)

def Extra.both : Extra c where
  check r h := X.check r h ∧ Y.check r h
  pr := X.pr.and Y.pr
  valid h a := ⟨X.valid h a,Y.valid h a⟩

def Extra.ofHead (B : Parts c) : Extra c where
  check r h := Run r B.head h
  pr := pr_run B.head PR.id
  valid h := (run_std B.head h).mpr

theorem make : ∃ d : Test (accepts c),
    ∀ {β : Type} [LinearOrder β] [Zero β] {T : ℕ → β → β → Prop}
      (r : RawModel T) (z : β), Run r d z ↔ Pass r A z ∧ X.check r z := by
  obtain ⟨k,n,e⟩ := (pr_run A.head PR.id).and X.pr
  have b {β : Type} [LinearOrder β] [Zero β] {T : ℕ → β → β → Prop}
      (r : RawModel T) (z : β) : r.run (Raw.bit k) z r.one ↔ Pass r A z ∧ X.check r z := by
    rw [pass_run]; exact (r.bit_iff k n z).trans (e r z)
  refine ⟨⟨_,Raw.bit_noSearch n,?_⟩,b⟩
  intro z
  apply Part.eq_some_iff.mpr
  split
  · next h => exact (b M _).mpr ⟨(pass_standard A _).mpr h,X.valid z h⟩
  · next h => exact ((M).bit_output k n z).resolve_right fun t => h ((pass_standard A _).mp ((b M _).mp t).1)

def strengthen : Parts c := {A with head := (make A X).choose}
def meet : Parts c := strengthen A (Extra.ofHead B)

theorem pass_more (h : α) : Pass R (strengthen A X) h ↔ Pass R A h ∧ X.check R h :=
  (pass_run R _ h).trans ((make A X).choose_spec R h)

theorem pass_meet (h : α) : Pass R (meet A B) h ↔ Pass R A h ∧ Pass R B h :=
  (pass_more R _ _ h).trans (and_congr_right' (pass_run R B h).symm)

theorem pass_stack (h : α) : Pass R (strengthen (strengthen A X) Y) h ↔
    Pass R (strengthen A (X.both Y)) h := by
  rw [pass_more,pass_more,pass_more]; exact and_assoc

theorem meet_standard (h : ℕ) : Pass M (meet A B) h ↔ c.verify (R5UpperChecker.tag h) (val h) :=
  pass_standard _ _

theorem guard_more (x : α) : Guard R (strengthen A X) x ↔ Guard R A x ∧
    (R.zero < Len A R x → X.check R (Dig R A x R.zero)) := by
  constructor
  · intro h
    have test := fun n => (pass_more R A X _).mp (h.2.1 n)
    exact ⟨⟨h.1,fun n => (test n).1,h.2.2⟩,fun n => (test n).2⟩
  rintro ⟨h,v⟩
  exact ⟨h.1,fun n => (pass_more R A X _).mpr ⟨h.2.1 n,v n⟩,h.2.2⟩

theorem guard_meet (x : α) : Guard R (meet (strengthen A X) (strengthen A Y)) x ↔
    Guard R (strengthen A X) x ∧ Guard R (strengthen A Y) x := by
  constructor
  · intro h
    have test := fun n => (pass_meet R (strengthen A X) (strengthen A Y) _).mp (h.2.1 n)
    exact ⟨⟨h.1,fun n => (test n).1,h.2.2⟩,⟨h.1,fun n => (test n).2,h.2.2⟩⟩
  rintro ⟨h,v⟩
  exact ⟨h.1,fun n => (pass_meet R _ _ _).mpr ⟨h.2.1 n,v.2.1 n⟩,h.2.2⟩

variable {U : Type} [Nonempty U] {V : Relation U} (L : Layer V)
section
variable [LinearOrder (N L)] [_root_.Zero (N L)] (r : RawModel (E L))
include r in
theorem accepts_pass (h : N L) : Accepted L A h ↔ Pass r A h := by
  rw [Pass,(proj L r).1,(proj L r).2]; rfl

theorem accepted_more (h : N L) : Accepted L (strengthen A X) h ↔ Accepted L A h ∧ X.check r h := by
  rw [accepts_pass _ L r,accepts_pass A L r,pass_more]
end

theorem accepted_meet (h : N L) : Accepted L (meet A B) h ↔ Accepted L A h ∧ Accepted L B h := by
  obtain ⟨l,z,⟨r⟩⟩ := model L
  rw [accepts_pass _ L r,accepts_pass A L r,accepts_pass B L r,pass_meet]

theorem record_more (h x y t : N L) : Record L (strengthen A X) h x y t ↔ Record L A h x y t := Iff.rfl

theorem record_meet (fuel : indexOf A.fuel.code = indexOf B.fuel.code) (h x y t : N L) :
    Record L (meet A B) h x y t ↔ Record L B h x y t := by
  rw [meet,record_more,Record,Record,fuel]

theorem accepted_stack (h : N L) : Accepted L (strengthen (strengthen A X) Y) h ↔
    Accepted L (strengthen A (X.both Y)) h := by
  obtain ⟨l,z,⟨r⟩⟩ := model L
  rw [accepts_pass _ L r,accepts_pass _ L r,pass_stack]

variable {extra : Leaves}
theorem translate_more (tr : Translate A extra) : Translate (strengthen A X) extra := by
  intro U _ V L scene h ok
  obtain ⟨l,z,⟨r⟩⟩ := model L
  exact tr L scene h ((accepted_more A X L r h).mp ok).1

theorem translate_meet_right (fuel : indexOf A.fuel.code = indexOf B.fuel.code)
    (tr : Translate B extra) : Translate (meet A B) extra := by
  intro U _ V L scene h ok F G read
  apply tr L scene h ((accepted_meet A B L h).mp ok).2 F G
  intro x y
  exact (read _ _).trans (exists_congr fun t => record_meet A B L fuel h x y t)

end
end R5TranslateVerified
