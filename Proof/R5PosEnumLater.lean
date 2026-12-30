import R5PosEnumBelt
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
noncomputable section
namespace R5Pos.Enum
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep Zeta
open scoped Ordinal
variable {F : Base}
variable {x a b y h : Expr} {c : Column} {n v i j k : ℕ} {w : GlobalWO} {θ : Ordinal.{0}}

open Fork (handle token chunk chunk_solid two)
open Diag (ctrl)
noncomputable def later : ℕ → Base
  | 0 => omegaBase
  | j+1 => (later j).next

abbrev laterD (j : ℕ) := (later j).diagonal

theorem second_fixed (w : GlobalWO) (z : BTBMS.Std) (e : enc z.val = double 2 (upper n)) (j : ℕ) :
    laterD j (rk w z) = rk w z := by
  have i : Lift omegaBase.fn w 0 (base n) := fun t => joint_lift w n ((List.prefix_append ..).trans t)
  have h : Lift omegaBase.next.fn w 2 (upper n) := fun t => promote (F:=omegaBase) i (base_solid n) (j:=2) rfl (by decide) t
  have s : Solid (upper n) := by
    obtain ⟨x,t,l⟩ := (row_props (i:=0) (base_solid n) 1).1
    change ctrl 3 (base n) = _ at t
    refine ⟨x.snoc (head 7 (token 8)),by change (ctrl 3 (base n)).snoc _ = _;rw [t,Expr.append_snoc];rfl,?_⟩
    intro c m
    rcases List.mem_append.mp m with f|f
    · exact l _ f
    obtain rfl := List.mem_singleton.mp f;simp [head]
  have a := double_fixed (fun j => later (j+1)) (fun _ => rfl) 3 (i:=2) (b:=base n) (w:=w) h s rfl z e j
  exact inherit_seq later (fun _ => rfl) (Order.le_succ j) a

variable {α : Ordinal.{0}}
theorem later_cofinal (w : GlobalWO) (h : α < B w) :
    ∃ (n : ℕ) (z : BTBMS.Std), enc z.val = double 2 (upper n) ∧ α < rk w z ∧ rk w z < B w ∧
      ∀ j, laterD j (rk w z) = rk w z := by
  letI := w
  obtain ⟨n,x,e,l,_,_⟩ := high_cofinal w h
  obtain ⟨u,g,t⟩ := (generated_iff _).mp (generated_double n)
  let y : BTBMS.Std := ⟨u,g⟩
  refine ⟨n,y,t,?_,Ordinal.typein_lt_type _ y,second_fixed w y t⟩
  apply l.trans_le
  apply path_le;apply R4Prefix.columns (generated_of_std y.property)
  rw [show enc y.val = double 2 (upper n) from t,e];exact List.prefix_append ..

theorem later_strict (w : GlobalWO) (h : α < B w) : Ordinal.nfpFamily laterD (Order.succ α) < B w := by
  obtain ⟨_,_,_,l,u,f⟩ := later_cofinal w h
  exact (Ordinal.nfpFamily_le_fp (fun i => (later i).continuous.monotone) (Order.succ_le_iff.mpr l)
    (fun i => (f i).le)).trans_lt u

theorem later_closed (w : GlobalWO) (j : ℕ) (i : θ < B w) (h : α < B w) : (later j).level θ α < B w := by
  obtain ⟨_,_,_,l,u,f⟩ := later_cofinal w (max_lt i h)
  obtain ⟨r,t⟩ := max_lt_iff.mp l
  have e := f j
  exact (((later j).regular θ).strictMono t).trans_eq
    ((congrArg ((later j).level θ) e.symm).trans (((later j).fp r).trans e)) |>.trans u

#print axioms later_cofinal
#print axioms later_strict
#print axioms later_closed
end R5Pos.Enum
