import R5KHostAddressSize
import R5KWideTransferStep

/-! 以真实标签指定冻结区段。普通 seed 4 下只选一次地址，跨标签也能用登记真边。 -/
set_option autoImplicit false
noncomputable section
namespace R5KHostAddress
open Ordinal OneY.PairPTO R5KFullRoute R5KFairOrdinary R5KUniformSource
open R5KLowerRestart
open R5KLowerGap (fourth)
open R5TRExtraComplete (globalWO)
open R5KWideSeed (stack order Below Path)
open R5KWideSeed.Joint (Cell)
open R5KWideTransfer (Step)
open QB.History.Phys (follow)

theorem existsName (x : Chosen) : ∃ i : D, R5KFairCompile.Inc o i = loc x := by
  letI := o
  have l := ((localChart x).chart.bound (row x)).trans_le ((localChart x).low.le.trans (min_le_right κ A))
  exact typein_surj ((· < ·) : D → D → Prop) (l.trans (typein_lt_type _ FairRun.graph.a))

def cell (x : Chosen) : R5KWideSeed.Joint.Cell := (label x,(existsName x).choose)

theorem sameProgram {x y : Chosen} (f : (label x).unpair.2 = (label y).unpair.2)
    (e : row x = row y) : (cell x).2 = (cell y).2 := by
  apply (R5KFairCompile.Inc o).injective
  rw [show R5KFairCompile.Inc o (cell x).2 = loc x from (existsName x).choose_spec,
    show R5KFairCompile.Inc o (cell y).2 = loc y from (existsName y).choose_spec]
  have k (a b : ℕ) (v : Eligible a) (u : Eligible b) (h : a = b) :
      (guide v).chart.loc (row x) = (guide u).chart.loc (row y) := by subst b; rw [e]
  exact k _ _ _ _ f

theorem cross {x y : Chosen} (l : prior x y) : order (cell x) (cell y) := by
  letI := o
  rcases (lex x y).mp l with k|⟨e,_⟩
  · exact .left _ _ k
  unfold cell
  rw [e]
  exact .right _ ((typein_lt_typein _).mp ((existsName x).choose_spec.trans_lt
    ((inside_block x y e l).trans_eq (existsName y).choose_spec.symm)))

def address : prior ↪r R5KWideSeed.prior fourth := by
  letI := globalWO
  exact RelEmbedding.ofMonotone (fun x => ⟨(stack (cell x)).val,
    (show (stack (cell x)).val.val < R5KWideSeed.top.val from (stack _).property).trans
    R5KWideSeed.top_lt⟩) (fun _ _ h => stack.map_rel_iff.mpr (cross h))

def path (x : Chosen) := R5KWideSeed.address (address x)

theorem read_address (x : Chosen) : path x ≠ [] ∧
    Path (BTBMS.seed 4) (address x).val.val (path x) ∧
    follow (BTBMS.seed 4) (path x) = some (address x).val.val ∧
    ∃ t, R5KWideSeed.Frozen.active (3 * label x) FairRun.route t (cell x).2.val
      (address x).val.val := by
  have v := R5KWideSeed.address_spec (address x)
  exact ⟨R5KWideSeed.address_ne _,v,v.read.1,
    (R5KWideSeed.Frozen.block _ FairRun.route).seated (cell x).2⟩

theorem compare (x y : Chosen) : KB.Before (path x) (path y) ↔ Prior host x.val y.val :=
  ((read_address x).2.1.compare (read_address y).2.1).trans address.map_rel_iff

theorem drop {x y : Chosen} (l : Prior host x.val y.val) :
    Step (address y).val (address x).val ∧ ∀ L,
    R5KWideSeed.Joint.ShowAll (address y).val.val (cell x) L := by
  have h := cross (x:=x) (y:=y) l
  exact ⟨R5KWideTransfer.native _ (R5KWideSeed.Joint.can h),fun L =>
    (R5KWideSeed.Joint.joint_iff L).mpr h⟩

theorem enter (x : Chosen) : Step fourth (address x).val :=
  R5KWideTransfer.entry.lower (stack (cell x)).property.le

end R5KHostAddress
