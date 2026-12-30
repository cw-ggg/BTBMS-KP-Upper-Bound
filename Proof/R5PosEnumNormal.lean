import R5PosForkWindow
set_option autoImplicit false
noncomputable section
namespace R5Pos.Enum
open Ordinal
open scoped Ordinal

structure Base where
  fn : Ordinal.{0} → Ordinal.{0}
  normal : Order.IsNormal fn
  pos : 0 < fn 0

namespace Base
variable (F : Base) {θ a b : Ordinal.{0}}

noncomputable def level (θ : Ordinal.{0}) : Ordinal.{0} → Ordinal.{0} :=
  if θ = 0 then F.fn else derivFamily fun (⟨u,_⟩ : Set.Iio θ) => level u
termination_by θ

abbrev lower (θ : Ordinal.{0}) (i : Set.Iio θ) := F.level i.val

theorem zero : F.level 0 = F.fn := by rw [level,if_pos rfl]

theorem above (p : θ ≠ 0) : F.level θ = derivFamily (F.lower θ) := by
  rw [level,if_neg p]

theorem regular (θ : Ordinal.{0}) : Order.IsNormal (F.level θ) := by
  rw [level];split
  · exact F.normal
  exact isNormal_derivFamily _

theorem fp (h : b < θ) : F.level b (F.level θ a) = F.level θ a := by
  rw [F.above h.ne_bot]
  exact derivFamily_fp (f:=F.lower θ) (i:=⟨b,h⟩) (F.regular b) _

theorem descend (h : F.level θ a = a) (l : b ≤ θ) : F.level b a = a := by
  rcases l.eq_or_lt with rfl|l
  · exact h
  exact (congrArg (F.level b) h.symm).trans ((F.fp l).trans h)

theorem positive (θ a : Ordinal.{0}) : 0 < F.level θ a := by
  have h : 0 < F.level 0 0 := by rw [F.zero];exact F.pos
  rcases eq_or_ne θ 0 with rfl|p
  · exact h.trans_le ((F.regular _).monotone bot_le)
  exact h.trans_le (((F.regular _).monotone bot_le).trans_eq (F.fp p.bot_lt))

abbrev diagonal (θ : Ordinal.{0}) := F.level θ 0

theorem strict : StrictMono F.diagonal := by
  intro u v h
  exact ((F.regular _).strictMono (F.positive v 0)).trans_eq (F.fp h)

theorem continuous : Order.IsNormal F.diagonal := by
  refine ⟨F.strict,?_⟩
  intro a ha b hb
  let S := fun j : Set.Iio a => F.diagonal j.val
  have u : (⨆ j, S j) ≤ b := Ordinal.iSup_le_iff.mpr fun j => hb ⟨j.val,j.property,rfl⟩
  rw [diagonal,F.above ha.ne_bot,derivFamily_zero]
  refine le_trans (nfpFamily_le_fp (fun i => (F.regular _).monotone) bot_le ?_) u
  intro i
  letI : Nonempty (Set.Iio a) := ⟨i⟩
  change F.level i.val _ ≤ _
  rw [(F.regular _).map_iSup bddAbove_of_small]
  apply Ordinal.iSup_le_iff.mpr
  intro j
  let t : Set.Iio a := ⟨max (Order.succ i.val) j.val,max_lt (ha.succ_lt i.property) j.property⟩
  have p : i.val < t.val := (Order.lt_succ i.val).trans_le (le_max_left ..)
  have q : S j ≤ S t := F.strict.monotone (le_max_right ..)
  exact ((F.regular _).monotone q).trans ((F.fp p).le.trans (Ordinal.le_iSup S t))

def next : Base where
  fn := deriv F.diagonal
  normal := isNormal_deriv _
  pos := by
    have h := (F.continuous.monotone (show 0 ≤ deriv F.diagonal 0 from bot_le)).trans_eq
      (deriv_fp F.continuous _)
    exact (F.positive 0 0).trans_le h

end Base
open OrdinalBridge.TbmsLower.Beyond (enumerator diag diag_normal)
def gammaBase : Base where
  fn := enumerator
  normal := Fork.normal
  pos := (OrdinalBridge.TbmsLower.phi_positive 0 0).trans_le
    ((diag_normal.monotone bot_le).trans_eq (deriv_fp diag_normal _))

#print axioms Base.next
#print axioms gammaBase
end R5Pos.Enum
