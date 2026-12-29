import R5NewModesRead

/-! 由同一截断内的两类截面及读值一致性证明概括式在全部赋值上成立。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewClock.Proof.Low
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation R5TranslateVerified
open R5TranslateLow
open R5UpperChecker (emit put)
open GapStudy.RealClock.Syntax (clock cut edge)
variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    {D : Basis M} [OrderedBasis D] {W : Scope D} {A : Frame W}
    {B F : Bool → Obj D} {V : Obj D → Obj D → Obj D → Prop} {t : Obj D}
    {L : Obj D → Obj D → Prop} {y g u v : Obj D} {p q x i : M.N}
variable {R} (P : Pool W B F)
    (E : Equations R (Pool.domain F) g (atoms R A B F V L) (Pool.change B F))
    (T : Tags R A B V t)
variable (ht : W.has t) {b : M.N}
include P E T ht

theorem ca_num (m : mem y (Pool.domain F)) (r : CARead T F g .num b y) :
    let p := moved R false R.zero b
    let d := R.S (dep R p)
    let x := R.S d
    Sat D g (ca R 0 x (code R (bind R 0 (init R d) x) p)) y := by
  obtain ⟨Q,⟨o,s,u,k⟩,read⟩ := r
  let a : A.view.R := ⟨o,(A.power.2 o).mpr ⟨Scope.down ht s,u⟩⟩
  have n := T.real a
  obtain ⟨z,w⟩ : ∃ z, Write B F y R.zero (T.X a) z := P.write m (nat_mem D R.zero) n
  refine (E.quantifier false R.zero _ _ m).mpr ⟨z,w.1,w.2.1, (sat_con E w.1).mpr ⟨?_,?_⟩⟩
  · exact (sat_rel P E _ w.1 n n w.2.2 w.2.2).mpr ((T.gateX _ n).mpr ⟨a,rfl⟩)
  apply (sat_num P E T w.1).mpr
  intro i z' h
  have d (j : M.N) : R.S j ≠ R.zero := by rw [R.s,R.z]; exact ((R.M.zero _).trans_lt (R.M.lt_next _)).ne'
  have l := h.keep (d _) n w.2.2
  exact (sat_both E h.1).mpr ((sat_rel P E _ h.1 (T.num_in i) n h.2.2 l).trans
    ((T.member i a).trans ((k _ (nat_mem D i)).trans ((read _ n _ w).1 rfl i _ h))))
theorem ca_real (m : mem y (Pool.domain F)) (r : CARead T F g .real b y) :
    let p := moved R false R.zero b
    let d := R.S (dep R p)
    let x := R.S d
    Sat D g (ca R 1 x (code R (bind R 1 (init R d) x) p)) y := by
  obtain ⟨Q,⟨o,s,u,k⟩,read⟩ := r
  let a : A.view.F := ⟨o,Scope.down ht s,u⟩
  have n := T.family a s
  obtain ⟨z,w⟩ : ∃ z, Write B F y R.zero (T.Y a) z := P.write m (nat_mem D R.zero) n
  refine (E.quantifier false R.zero _ _ m).mpr ⟨z,w.1,w.2.1, (sat_con E w.1).mpr ⟨?_,?_⟩⟩
  · exact (sat_rel P E _ w.1 n n w.2.2 w.2.2).mpr ((T.gateY _ n).mpr ⟨a,s,rfl⟩)
  apply (sat_real P E T w.1).mpr
  intro i z' h
  have d (j : M.N) : R.S j ≠ R.zero := by rw [R.s,R.z]; exact ((R.M.zero _).trans_lt (R.M.lt_next _)).ne'
  have l := h.keep (d _) n w.2.2
  exact (sat_both E h.1).mpr ((sat_rel P E _ h.1 (T.real i) n h.2.2 l).trans
    ((T.upper i a s).trans ((k _ i.property).trans ((read _ n _ w).2 rfl i _ h))))

theorem valid_ca {k : Kind} (h : CA R k b p) (d : CAData T F g k b) :
    Valid D (Pool.domain F) g p := by
  intro y m
  rw [h.2.2.2.2]
  apply (sat_imp E m).mpr
  intro c
  cases k with
  | num => exact ca_num P E T ht m (d _ m c)
  | real => exact ca_real P E T ht m (d _ m c)

end R5NewClock.Proof.Low
