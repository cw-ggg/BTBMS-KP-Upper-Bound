import R5PosEnumWindow
set_option autoImplicit false
noncomputable section
namespace R5Pos.Enum
open R5AdmissibleDomain TBMS.Native
open TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry R4Validity Deep
variable {α : Ordinal.{0}}

theorem both (w : GlobalWO) (h : α < B w) :
    ∃ (n : ℕ) (z : BTBMS.Std), enc z.val = double 2 (upper n) ∧ α < rk w z ∧ rk w z < B w ∧
      ∀ j, familyD j (rk w z) = rk w z ∧ laterD j (rk w z) = rk w z := by
  obtain ⟨n,z,e,l,u,f⟩ := later_cofinal w h
  have r : joint (rk w z) = rk w z := down (F:=omegaBase) (f 0)
  refine ⟨n,z,e,l,u,fun j => ⟨?_,f j⟩⟩
  exact (congrArg (familyD j) r.symm).trans
    ((Ordinal.derivFamily_fp (f:=familyD) (i:=j) (stage j).continuous _).trans r)

theorem all_fixed (w : GlobalWO) (j : ℕ) : familyD j (B w) = B w ∧ laterD j (B w) = B w := by
  letI := w
  have e : B w = ⨆ n : ℕ, rk w (point (n+1)) := by
    apply le_antisymm
    · apply le_of_forall_lt
      intro a ha
      obtain ⟨n,h⟩ := large w ha
      exact h.trans_le (Ordinal.le_iSup _ n)
    exact Ordinal.iSup_le (fun _ => (Ordinal.typein_lt_type _ _).le)
  have aux (f : Ordinal.{0} → Ordinal.{0}) (reg : Order.IsNormal f)
      (get : ∀ a < B w, ∃ t, a < t ∧ t < B w ∧ f t = t) : f (B w) = B w := by
    apply le_antisymm _ reg.strictMono.le_apply
    conv => lhs;rhs;rw [e]
    rw [reg.map_iSup Ordinal.bddAbove_of_small]
    apply Ordinal.iSup_le
    intro n
    obtain ⟨t,l,u,p⟩ := get _ (Ordinal.typein_lt_type _ _)
    exact (((reg.strictMono l).trans_eq p).trans u).le
  refine ⟨aux _ (stage j).continuous ?_,aux _ (later j).continuous ?_⟩
  · intro a h
    obtain ⟨_,_,_,l,u,f⟩ := both w h
    exact ⟨_,l,u,(f j).1⟩
  intro a h
  obtain ⟨_,_,_,l,u,f⟩ := both w h
  exact ⟨_,l,u,(f j).2⟩

#print axioms both
#print axioms all_fixed
end R5Pos.Enum
