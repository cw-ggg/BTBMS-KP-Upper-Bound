import R5NewStation
import R5NewStationBase

/-! §6 的标准结构满足全部底表。用于原程序时，域条件只在实际标记者上检验。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5600
noncomputable section
namespace R5NewStation
open GapStudy GapStudy.Refutation GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open IBLP.Shift
open R5IblpStations (G Q)
variable (q : Primitive.Presented)

theorem ordinary_iff (p : Low) (e : Pure p) (a : Env ordinary) :
    (actual q).eval a.n p ↔ p.eval a := by
  induction p generalizing a with
  | eq | rel => exact Iff.rfl
  | mem | elem => exact e.elim
  | neg p ih => exact not_congr (ih e a)
  | and p q ip iq => exact and_congr (ip e.1 a) (iq e.2 a)
  | all k p ih =>
    cases k
    · exact forall_congr' fun x => ih e (a.bind .num x)
    exact e.elim

theorem base : (actual q).Base q where
  toRules := rules q
  zero := (Raw.standardModel.zero_graph _ _).mpr rfl
  succ i := (Raw.standardModel.succ_graph _ _).mpr rfl
  domain {w n} e := by
    change standard (indexOf q.domain_code) n n
    rw [q.domain_test.exact]
    exact ((R5TriUpper.ext q).correct w n |>.mp e).choose
  relation {i j} e := by
    change standard (indexOf q.relation_code) i j
    rwa [q.relation_test.exact]
  numbers i a := by
    let b : Env ordinary := ⟨a,fun _ _ => False,fun _ _ => False⟩
    exact (ordinary_iff q _ (numerical i).1 b).mpr ((numerical i).2 b)

theorem model_iff (d : ℕ) :
    ((actual q).Base q ∧ ∀ i ≤ d, (actual q).start i) ↔ R (G d) + 1 < q.otp :=
  ⟨fun e => (start_iff q d).mp (e.2 d le_rfl),fun e => ⟨base q,((initial q d).mpr e).2⟩⟩
end R5NewStation
