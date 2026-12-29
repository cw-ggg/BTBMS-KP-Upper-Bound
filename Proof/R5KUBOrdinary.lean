import R5KUBCone

/-! 普通历史的整体系和局部一阶归纳。子支逐个可证与单份证明分开。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace R5KUB
open R4Forest.Histories (value represented)
open R5UpperSeeds (follows next_genuine)
open OneY.PairPTO OneY.PairPTO.ACA Calibration Second R5KFullRoute Ordinal
open OmegaY.PTO.Gap Thin Reduct GapStudy.Separation
open R5AdmissibleDomain (zeroStep zeroStep_value code value_code)
open R5KFairOrdinary (ρ B seed)
open scoped Classical

noncomputable def idx (s : ℕ) := indexOf (plain (branch_pr s)).choose

theorem exactIdx (s : ℕ) : standard (idx s) = branchAt s := (plain (branch_pr s)).choose_spec.2

def success (s : ℕ) := Derives (Readback.thin ∅) truth (Bare.ax (inductionOn (idx s)))

def allSuccess := Derives (Readback.thin ∅) truth
    (Bare.ax (inductionOn (indexOf (plain move_pr).choose)))

theorem all_iff : allSuccess ↔ B < κ := by
  rw [allSuccess,true_induction,(plain move_pr).choose_spec.2,all_small]

theorem success_iff {s : ℕ} {x : BTBMS.Std} (v : value s = some x.val) :
    success s ↔ ρ x < κ := by
  rw [success,true_induction,exactIdx,branch_small v]

def run {U : Type} {V : Relation U} (H : HeadData V) (s : ℕ) :=
  ∃ P, Reals V P ∧ Descent.Path (Eliminate.relation H) (Eliminate.relation H (idx s)) P

theorem run_iff {s : ℕ} {x : BTBMS.Std} (v : value s = some x.val) :
    (∃ (U : Type) (V : Relation U) (H : HeadData V), Faithful H ∧ run H s) ↔ κ ≤ ρ x := by
  constructor
  · rintro ⟨U,V,H,m,a⟩
    letI : Nonempty U := ⟨H.omega⟩
    obtain ⟨_,g⟩ := Bare.named H
    letI : Nonempty (Num V) := g.frame.sorts.num
    apply le_of_not_gt
    intro l
    have b := m.low (k:=idx s) (by rw [exactIdx,branch_small v]; exact l)
    have q := Bare.Reglue.arithmetic H
    obtain ⟨P,_⟩ := q.existsSet
    have e : Descent.restrict (Eliminate.relation H) none (idx s) = Eliminate.relation H (idx s) := by
      funext i j; simp [Descent.restrict,Descent.inside]
    have u := (Descent.noDesc_real q (idx s) (ρ:=fun _ => Classical.arbitrary _) (η:=fun _ => P)).mpr b
    rw [Descent.noDesc,Formula.Real,Descent.descending_real,e] at u
    exact u a
  intro l
  obtain ⟨U,V,H,m⟩ := universal
  exact ⟨U,V,H,m.faithful,(m.relation _).mpr (by
    rw [exactIdx,←not_not (a:=Tall _),←small_iff,branch_small v]; exact l.not_gt)⟩

theorem seed_exact : κ < B ↔ ∃ m, ¬success (zeroStep m) := by
  letI := R5TRExtraComplete.globalWO
  constructor
  · intro l
    obtain ⟨x,e⟩ := typein_surj BTBMS.Std.lt l
    obtain ⟨m,h⟩ := R5AdmissibleDomain.cover x.property
    exact ⟨m,fun a => (e.ge.trans ((typein_le_typein BTBMS.Std.lt).mpr
      (show ¬ BTBMS.Std.lt (seed m) x from not_lt.mpr h))).not_gt
        ((success_iff (x:=seed m) (zeroStep_value m)).mp a)⟩
  rintro ⟨m,h⟩
  exact (le_of_not_gt fun l => h ((success_iff (x:=seed m) (zeroStep_value m)).mpr l)).trans_lt
    (typein_lt_type _ _)

theorem one_run : κ < B ↔ ∃ (m : ℕ) (U : Type) (V : Relation U) (H : HeadData V),
    Faithful H ∧ run H (zeroStep m) := by
  rw [seed_exact]; apply exists_congr
  intro m
  rw [success_iff (x:=seed m) (zeroStep_value m),run_iff (x:=seed m) (zeroStep_value m),not_lt]

theorem same_iff : κ = B ↔ ¬allSuccess ∧ ∀ m, success (zeroStep m) := by
  rw [all_iff,←not_exists_not,←seed_exact,not_lt,not_lt,le_antisymm_iff]

theorem exact_child {s : ℕ} {x : BTBMS.Std} (v : value s = some x.val) :
    (¬success s ∧ ∀ j, follows s j → success j) ↔ ρ x = κ := by
  rw [success_iff v,not_lt]
  constructor
  · rintro ⟨h,d⟩
    apply le_antisymm _ h
    apply le_of_not_gt
    intro t
    obtain ⟨j,m,a⟩ := next_level v t
    obtain ⟨_,y,_,u,_⟩ := next_genuine m
    let Y : BTBMS.Std := ⟨y,(represented _).mpr ⟨j,u⟩⟩
    exact a.not_gt ((place_eq (x:=Y) u).trans_lt ((success_iff (x:=Y) u).mp (d j m)))
  intro e
  refine ⟨e.ge,?_⟩
  intro j m
  obtain ⟨_,y,_,u,_⟩ := next_genuine m
  let Y : BTBMS.Std := ⟨y,(represented _).mpr ⟨j,u⟩⟩
  exact (success_iff (x:=Y) u).mpr ((place_eq (x:=Y) u).symm.trans_lt
    ((descent m).trans_eq ((place_eq v).trans e)))

end R5KUB
