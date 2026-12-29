import R5KGraphCeilingGate
import R5KPriceRanksLocal

/-! 在每档最小端点处取移动带模型。 -/
set_option autoImplicit false
noncomputable section
namespace R5KGraphCeiling
open Ordinal OmegaY.PTO R5KFairCompile R5KLowerRestart
open R5KLowerRestart.FairRun (graph X)
open R5KPriceRanks.Moving (C make)
open R5KFairLevels (O)

theorem subrank (o : OrderD) (p : C) :
    letI := o
    typein ((· < ·) : C → C → Prop) p = Inc o p.val := by
  letI := o
  let e : Subrel ((· < ·) : C → C → Prop) (· < p) ≃r
      Subrel ((· < ·) : D → D → Prop) (· < p.val) := {
    toFun x := ⟨x.val.val,x.property⟩
    invFun y := ⟨⟨y.val,y.property.trans p.property⟩,y.property⟩
    left_inv _ := rfl
    right_inv _ := rfl
    map_rel_iff' := Iff.rfl }
  exact (type_subrel _ p).symm.trans ((type_eq.mpr ⟨e⟩).trans (type_subrel _ p.val))

/-- 当前端点严格早于 a。支点本身是每档较低键的端点。 -/
theorem atEdge (o : OrderD) (K r : ℕ) {n m : ℕ} (lt : m < n) (h : K+1+2*(r+1) ≤ n) :
    ∃ z : O, floor o m ≤ z ∧ z < floor o n ∧ omega0 ^ z = z ∧ mu (K+1) r < z := by
  letI := o
  letI : Countable X := Function.Injective.countable (f:=fun x : X => (x.born,x.original))
    (fun _ _ l => Route.Name.ext (Prod.mk.inj l).1 (Prod.mk.inj l).2)
  obtain ⟨v,⟨p,l,e⟩,t⟩ := atFloor o n
  have small : v < graph.a := (typein_lt_typein _).mp (t.trans_lt ((below o n).trans_le (upper o)))
  let a : C := ⟨p,l.trans small⟩
  let w := make (K+1) (r+1) a ⟨v,small⟩ (lower e h)
  obtain ⟨x,b,g⟩ := graph.reflect m e (R5KLowerGap.between n).1 (R5KLowerGap.prices lt)
  have low : End m p := ⟨⟨x,b.trans p.property⟩,b,g⟩
  refine ⟨Inc o p,floor_le low,((typein_lt_typein _).mpr l).trans_eq t,?_,?_⟩
  · rw [← show _ = Inc o p from subrank o a]; exact w.fixed
  exact w.smaller.trans_eq (subrank o a)

theorem omega_le (o : OrderD) : omegaType ≤ limit o := by
  apply omegaType_le_scales.trans
  apply Ordinal.iSup_le
  intro K
  apply (scale_lub K).2
  rintro _ ⟨r,rfl⟩
  obtain ⟨_,_,l,_,b⟩ := atEdge o K 1 (m:=0) (n:=K+1+2*(1+1)) (by omega) le_rfl
  exact (mu_arity K (r+1)).trans ((b.trans (l.trans (below o _))).le)

theorem lim (o : OrderD) : Order.IsSuccLimit (limit o) := by
  refine Ordinal.isSuccLimit_iff.mpr ⟨(bot_le.trans_lt (below o 0)).ne',
    Order.isSuccPrelimit_iff_succ_lt.mpr ?_⟩
  intro x l
  obtain ⟨n,k⟩ := Ordinal.lt_iSup_iff.mp l
  exact (Order.succ_le_iff.mpr k).trans_lt (below o n)

theorem fixed (o : OrderD) : omega0 ^ limit o = limit o := by
  have norm := isNormal_opow one_lt_omega0
  apply le_antisymm _ norm.strictMono.le_apply
  apply (norm.le_iff_forall_le (lim o)).mpr
  intro x l
  obtain ⟨n,k⟩ := Ordinal.lt_iSup_iff.mp l
  obtain ⟨z,a,b,e,_⟩ := atEdge o 0 0 (m:=n) (n:=n+3) (by omega) (by omega)
  exact ((norm.strictMono (k.trans_le a)).trans_eq e).le.trans (b.trans (below o _)).le

#print axioms omega_le
#print axioms fixed
end R5KGraphCeiling
