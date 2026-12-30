import R5PosEnumTower
set_option autoImplicit false
noncomputable section
namespace R5Pos.Enum
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep Zeta
open scoped Ordinal
variable {α θ : Ordinal.{0}} {n : ℕ} {z : BTBMS.Std}

theorem inherit_fixed {i j : ℕ} (l : i ≤ j) (h : familyD j α = α) : familyD i α = α := by
  exact inherit_seq stage (fun _ => rfl) l h

theorem seed_fixed (w : GlobalWO) (e : enc z.val = seed n) (j : ℕ) : familyD j (rk w z) = rk w z := by
  exact double_fixed stage (fun _ => rfl) 1 (i:=0) (b:=Diag.base n) (w:=w)
    (fun t => Fork.enumerate w n t) (Fork.solid_handle n) rfl z e j

theorem cofinal (w : GlobalWO) (h : α < B w) :
    ∃ (n : ℕ) (z : BTBMS.Std), enc z.val = seed n ∧ α < rk w z ∧ rk w z < B w ∧
      ∀ j, familyD j (rk w z) = rk w z := by
  letI := w
  obtain ⟨n,x,e,l,_,_⟩ := Fork.cofinal w h
  obtain ⟨u,g,t⟩ := (generated_iff _).mp (seed_std n)
  let y : BTBMS.Std := ⟨u,g⟩
  refine ⟨n,y,t,?_,Ordinal.typein_lt_type _ y,seed_fixed w t⟩
  apply l.trans_le
  apply path_le;apply R4Prefix.columns (generated_of_std y.property)
  rw [show enc y.val = seed n from t,e];exact List.prefix_append ..

theorem strict (w : GlobalWO) (h : α < B w) : Ordinal.nfpFamily familyD (Order.succ α) < B w := by
  obtain ⟨_,_,_,l,u,f⟩ := cofinal w h
  exact (Ordinal.nfpFamily_le_fp (fun i => (stage i).continuous.monotone) (Order.succ_le_iff.mpr l)
    (fun i => (f i).le)).trans_lt u

theorem closed (w : GlobalWO) (j : ℕ) (i : θ < B w) (h : α < B w) : (stage j).level θ α < B w := by
  obtain ⟨_,_,_,l,u,f⟩ := cofinal w (max_lt i h)
  obtain ⟨r,t⟩ := max_lt_iff.mp l
  have e := f j
  exact (((stage j).regular θ).strictMono t).trans_eq
    ((congrArg ((stage j).level θ) e.symm).trans (((stage j).fp r).trans e)) |>.trans u

#print axioms cofinal
#print axioms strict
#print axioms closed
end R5Pos.Enum
