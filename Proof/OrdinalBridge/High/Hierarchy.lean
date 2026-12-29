import OrdinalBridge.High.Guards

/-! The binary Veblen hierarchy with a variable normal base. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher
open Ordinal TBMS.PTO
open scoped Ordinal
noncomputable section
structure Seed where
  fn : Ordinal.{0} → Ordinal.{0}
  norm : Order.IsNormal fn
  large : ∀ a, ω ^ a ≤ fn a

section
variable (F : Seed)
def psi (θ : Ordinal.{0}) : Ordinal.{0} → Ordinal.{0} :=
  if θ = 0 then (fun a => F.fn a) else derivFamily fun (⟨u,_⟩ : Set.Iio θ) => psi u
termination_by θ

variable {θ a b : Ordinal.{0}}

abbrev subFn (θ : Ordinal.{0}) (u : Set.Iio θ) := psi F u.val

theorem psi_pos_eq (p : θ ≠ 0) : psi F θ = derivFamily (subFn F θ) := by
  rw [psi,if_neg p]

theorem psi_approx (p : θ ≠ 0) (h : b < psi F θ a) :
    ∃ (c : Ordinal.{0}) (l : List (Set.Iio θ)), b < l.foldr (subFn F θ) c ∧
      (c = 0 ∨ ∃ r < a, c = psi F θ r + 1) := by
  rw [psi_pos_eq F p] at h ⊢
  induction a using Ordinal.limitRecOn with
  | zero =>
    rw [derivFamily_zero,lt_nfpFamily_iff] at h
    obtain ⟨l,hl⟩ := h
    exact ⟨_,l,hl,.inl rfl⟩
  | add_one a _ =>
    rw [derivFamily_add_one,lt_nfpFamily_iff] at h
    obtain ⟨l,hl⟩ := h
    exact ⟨_,l,hl,.inr ⟨a,Order.lt_succ _,rfl⟩⟩
  | limit a ha ih =>
    rw [derivFamily_limit _ ha,Ordinal.lt_iSup_iff] at h
    obtain ⟨u,hu⟩ := h
    obtain ⟨c,l,hl,hc⟩ := ih _ u.property hu
    refine ⟨c,l,hl,hc.imp_right ?_⟩
    rintro ⟨r,hr,v⟩
    exact ⟨r,hr.trans u.property,v⟩

theorem psi_normal (θ : Ordinal.{0}) : Order.IsNormal (psi F θ) := by
  rw [psi]
  split
  · exact F.norm
  exact isNormal_derivFamily _

theorem psi_fp (h : b < θ) : psi F b (psi F θ a) = psi F θ a := by
  rw [psi_pos_eq F h.ne_bot]
  exact derivFamily_fp (f:=subFn F θ) (i:=⟨b,h⟩) (psi_normal F b) _

theorem psi_positive (θ a : Ordinal.{0}) : 0 < psi F θ a := by
  rcases eq_or_ne θ 0 with rfl|p
  · rw [psi,if_pos rfl]; exact (opow_pos _ omega0_pos).trans_le (F.large _)
  have e := psi_fp F (a:=a) (show 0 < θ from bot_lt_iff_ne_bot.mpr p)
  rw [psi,if_pos rfl] at e
  exact ((opow_pos _ omega0_pos).trans_le (F.large _)).trans_eq e

theorem diagonal_strict : StrictMono (fun θ => psi F θ 0) := by
  intro u v h
  exact ((psi_normal F _).strictMono (psi_positive F v 0)).trans_eq (psi_fp F h)

abbrev diag (a : Ordinal.{0}) := psi F a 0
abbrev enumerator : Ordinal.{0} → Ordinal.{0} := deriv (diag F)

theorem diag_normal : Order.IsNormal (diag F) := by
  refine ⟨diagonal_strict F,?_⟩
  intro a ha b hb
  let S := fun j : Set.Iio a => diag F j.val
  have u : (⨆ j, S j) ≤ b := Ordinal.iSup_le_iff.mpr fun j => hb ⟨j.val,j.property,rfl⟩
  rw [diag,psi_pos_eq F ha.ne_bot,derivFamily_zero]
  refine le_trans (nfpFamily_le_fp (fun i => (psi_normal F _).monotone) bot_le ?_) u
  intro i
  letI : Nonempty (Set.Iio a) := ⟨i⟩
  change psi F i.val _ ≤ _
  rw [(psi_normal F _).map_iSup bddAbove_of_small]
  apply Ordinal.iSup_le_iff.mpr
  intro j
  let t : Set.Iio a := ⟨max (Order.succ i.val) j.val,max_lt (ha.succ_lt i.property) j.property⟩
  have p : i.val < t.val := (Order.lt_succ i.val).trans_le (le_max_left ..)
  have q : S j ≤ S t := (diagonal_strict F).monotone (le_max_right ..)
  exact ((psi_normal F _).monotone q).trans ((psi_fp F p).le.trans (Ordinal.le_iSup S t))

theorem enum_approx (h : b < enumerator F a) :
    ∃ c n, b < (diag F)^[n] c ∧ (c = 0 ∨ ∃ u < a, c = enumerator F u + 1) := by
  induction a using Ordinal.limitRecOn with
  | zero =>
    rw [enumerator,deriv_zero_right,lt_nfp_iff] at h
    obtain ⟨n,hn⟩ := h;exact ⟨_,_,hn,.inl rfl⟩
  | add_one a _ =>
    rw [enumerator,deriv_add_one,lt_nfp_iff] at h
    obtain ⟨n,hn⟩ := h;exact ⟨_,_,hn,.inr ⟨a,Order.lt_succ _,rfl⟩⟩
  | limit a ha ih =>
    rw [enumerator,deriv_limit _ ha,Ordinal.lt_iSup_iff] at h
    obtain ⟨i,hi⟩ := h
    obtain ⟨c,n,hc,h'⟩ := ih _ i.property hi
    refine ⟨c,n,hc,h'.imp_right ?_⟩
    rintro ⟨u,hu,r⟩
    exact ⟨u,hu.trans i.property,r⟩

theorem base_fixed (h : F.fn a = a) : ω ^ a = a :=
  le_antisymm ((F.large _).trans_eq h) (isNormal_opow one_lt_omega0).strictMono.le_apply

theorem psi_zero : psi F 0 = F.fn := by rw [psi,if_pos rfl]

theorem enum_pos (a : Ordinal.{0}) : 0 < enumerator F a :=
  (psi_positive F _ _).trans_eq (deriv_fp (diag_normal F) a)

theorem enum_base (a : Ordinal.{0}) : F.fn (enumerator F a) = enumerator F a := by
  have e := psi_fp F (a:=0) (enum_pos F a)
  rw [psi_zero] at e
  have h := deriv_fp (diag_normal F) a
  exact (congrArg F.fn h.symm).trans (e.trans h)

def bump : Seed where
  fn := enumerator F
  norm := isNormal_deriv _
  large a := ((isNormal_opow one_lt_omega0).monotone (isNormal_deriv _).strictMono.le_apply).trans_eq
    (base_fixed F (enum_base F a))

def powerSeed : Seed := ⟨fun a => ω ^ a,isNormal_opow one_lt_omega0,fun _ => le_rfl⟩

theorem power_psi (θ : Ordinal.{0}) : psi powerSeed θ = phi θ := by
  induction θ using WellFoundedLT.induction with
  | ind θ ih =>
    by_cases p : θ = 0
    · subst θ;rw [psi_zero,phi,if_pos rfl];rfl
    rw [psi_pos_eq _ p,phi_pos_eq p]
    exact congrArg derivFamily (funext fun i => ih _ i.property)

theorem first_eq : (bump powerSeed).fn = Beyond.enumerator := by
  exact congrArg deriv (funext fun i => congrFun (power_psi i) 0)

#print axioms first_eq
end
end
end OrdinalBridge.TbmsLower.Higher
