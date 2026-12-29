import R5KLowerGapRecords
import R5KLowerGapBatch
import R5KLowerGapHelpers
import R5KLowerGapRoute
import R5KLowerGapNames

/-! The name order, prices and starting edge are common. The finite vocabulary,
worlds, rules and fees may depend on the source derivation. -/
set_option autoImplicit false
namespace R5KLowerGap.Graph
open BTBMS Ordinal GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin R4Logic
variable {X : Type} [LinearOrder X] {b : X} (G : Graph b)

def Script (o : IsWellOrder (Set.Iio b) (· < ·)) (Q : Declared.Order) :=
  ∃ (W : Type) (A : Arena (Set.Iio b) W), A.Rules (pos o) ∧ ∃ n k,
    A.ClosedAt (pos o) Q k ∧ ∀ p v : Set.Iio b, p < v → G.edge (J n) p.val v.val →
      ∀ i, ∃ w, A.endAt w = v ∧ A.nums w = {i} ∧ A.pay (k+9) w

variable {G}

theorem common {o : IsWellOrder (Set.Iio b) (· < ·)}
    (compile : R5KUpper.Compile (G.Script o)) : Bare.pto Schema.KNamed ≤ pos o G.a := by
  letI := o
  apply Bare.pto_le
  intro Q pr
  obtain ⟨F,fin,sub,_,proof⟩ := PureProof.guarded Q pr
  obtain ⟨_,A,r,n,k,paid,start⟩ := compile Q F fin sub proof
  obtain ⟨p,v,l,m,e⟩ := G.pair n
  have inc : StrictMono (pos o) := fun _ _ t => (typein_lt_typein _).mpr t
  exact (Arena.read r inc paid (start p v l e)).trans (Order.succ_le_iff.mpr (inc m))

theorem compare (ac : Acc BTBMS.Std.lt tip) (r : Restart b)
    (c : R5KUpper.Compile (G.Script (r.bound ac).choose)) :
    Bare.pto Schema.KNamed < rho ac := by
  letI := (r.bound ac).choose
  exact (common c).trans_lt ((typein_lt_type _ G.a).trans_le (r.bound ac).choose_spec)

theorem full (o : IsWellOrder BTBMS.Std BTBMS.Std.lt) (r : Restart b)
    (c : R5KUpper.Compile (G.Script (r.bound (o.wf.apply tip)).choose)) :
    letI := o
    Bare.pto Schema.KNamed < typein BTBMS.Std.lt tip ∧
    typein BTBMS.Std.lt tip < typein BTBMS.Std.lt fourth ∧
    typein BTBMS.Std.lt fourth < type BTBMS.Std.lt := by
  letI := o
  exact ⟨(compare _ r c).trans_eq (rank_eq o), (typein_lt_typein _).mpr star_lt,
    typein_lt_type _ fourth⟩

theorem noScript (o : IsWellOrder (Set.Iio Single.b) (· < ·)) :
    ¬ R5KUpper.Compile (Single.graph.Script o) := fun c =>
  Single.above.not_ge ((common c).trans_eq (Single.position o))

theorem fromTrees (ac : Acc BTBMS.Std.lt tip) (r : Restart b)
    (lower : Record.FromTrees (G.Script (r.bound ac).choose)) :
    Bare.pto Schema.KNamed < rho ac := compare _ r (Record.compile lower)

#print axioms fromTrees
#print axioms common
#print axioms compare
#print axioms full
#print axioms noScript
end R5KLowerGap.Graph
