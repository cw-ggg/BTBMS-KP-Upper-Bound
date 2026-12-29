import R5NewStationModel
import IBLPHistory.NoSearch

/-! §6 可直接使用同一受检树的比较程序。 -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewStation
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.Station
open OneY.PairPTO.ACA OmegaY.PTO.Gap IBLP IBLP.Shift
open R5AdmissibleDomain (S sizeS)
open R5AdmissibleRoot (H full_eq)
open R5UpperKB.Machine (implementation)
open R5TranslateCombined.Eval (checked)
open R5KTruthUpper (upperOrder order_exact ok)
open R5IblpStations (G Q)

abbrev tree := History.present (H (implementation checked) ok) (implementation checked).primitive

theorem same_program : tree.relation_code = (implementation checked).index ∧
    tree.declared.rel = upperOrder.rel ∧ ∀ n, tree.domain n := ⟨rfl,rfl,fun _ => trivial⟩

theorem tree_eq : tree.otp = upperOrder.otp :=
  (History.present_type _ _).trans (full_eq _ _).symm

theorem tree_start (d : ℕ) : (actual tree).start d ↔ R (G d) < sizeS := by
  rw [start_iff,tree_eq,order_exact,← Order.succ_eq_add_one,← Order.succ_eq_add_one,
    Order.succ_lt_succ_iff]

theorem tree_model (d : ℕ) :
    ((actual tree).Base tree ∧ ∀ i ≤ d, (actual tree).start i) ↔ R (G d) < sizeS :=
  (model_iff tree d).trans ((start_iff tree d).symm.trans (tree_start d))

theorem spectrum (d : ℕ) : (actual tree).start d ↔
    ∃ q : Declared.Order, derives S q ∧ R (G d) < q.otp := by
  rw [tree_start]
  constructor
  · intro l
    by_contra e
    exact l.not_ge (Fragments.upper convention (T:=S) fun q h => le_of_not_gt fun t => e ⟨q,h,t⟩)
  rintro ⟨q,h,t⟩
  exact t.trans_le (Fragments.instance_le convention (q:=q) h)

theorem starts_iff : (∀ d, (actual tree).start d) ↔ R Q ≤ sizeS := by
  rw [← R5IblpStations.full_iff]
  constructor
  · intro h d
    exact ⟨R5IblpStations.seat d,(R5IblpStations.spec d).1,(tree_start d).mp (h d)⟩
  intro h d
  obtain ⟨w,l,t⟩ := h d
  exact (tree_start d).mpr ((R5IblpStations.least w l).trans_lt t)

theorem cutoff_iff : (∃ d, ¬(actual tree).start d) ↔ sizeS < R Q := by
  rw [← not_le,← starts_iff,not_forall]

/-- 同型时只增加一站，所得外围图在原版就是 Q[d+2]。 -/
theorem tree_child (d : ℕ) (e : ¬(actual tree).start d) :
    R5TriUpper.B ≤ sizeS ∧ sizeS ≤ R (G d) ∧ sizeS < R (G (d+1)) ∧
    R (G (d+1)) ≤ R (op Q (d+2)) ∧ R (op Q (d+2)) < R Q := by
  have a := not_lt.mp (mt (tree_start d).mpr e)
  refine ⟨R5TriUpper.source.1,a,a.trans_lt (R5IblpStations.increasing (Nat.lt_succ_self _)),
    R5IblpStations.actual_child d,?_⟩
  rw [expand_op (Seed.rolls 0).pos]
  exact (R5IblpStations.bounded _).2

open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second

/-- 同一比较程序的归纳，域检验在每个 Numeric 模型中恒真。 -/
theorem tree_min {M : Model} (m : Numeric M) : HasMin M tree.declared ↔
    Induct (Reals M) (M.pred (indexOf (implementation checked).index)) := by
  letI := M.num
  obtain ⟨A,_⟩ := m.pa
  rw [min_iff m]
  constructor
  · intro h X p g n
    exact h X p (fun x _ k => g x (fun y l => k y (History.universal_works A _) l))
      n (History.universal_works A n)
  intro h X p g n _
  exact h X p (fun x k => g x (History.universal_works A _) (fun y _ l => k y l)) n
end R5NewStation
