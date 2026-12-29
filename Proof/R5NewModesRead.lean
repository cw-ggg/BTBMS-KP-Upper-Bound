import R5NewModesSpine

/-! 在同一张赋值表上读出带类型的全称、存在和双条件。 -/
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
include E

theorem sat_con (m : mem y (Pool.domain F)) :
    Sat D g (Con R p q) y ↔ Sat D g p y ∧ Sat D g q y := E.conjunction _ _ _ m

theorem sat_imp (m : mem y (Pool.domain F)) :
    Sat D g (imp R p q) y ↔ (Sat D g p y → Sat D g q y) := by
  rw [imp,E.negation _ _ m,E.conjunction _ _ _ m,E.negation _ _ m]
  tauto

theorem sat_both (m : mem y (Pool.domain F)) :
    Sat D g (both R p q) y ↔ (Sat D g p y ↔ Sat D g q y) := by
  rw [both,sat_con E m,sat_imp E m,sat_imp E m]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

include P

theorem sat_rel (k : M.N) (m : mem y (Pool.domain F)) (a : mem u (B false))
    (b : mem v (B false)) (h : Pool.look F false y (natObj D x) u)
    (j : Pool.look F false y (natObj D i) v) :
    Sat D g (Rel R k x i) y ↔ V (natObj D k) u v := by
  exact (E.atomic 1 (by decide) (R.pair k (R.pair x i)) _ m).trans
    ((atom_rel R A k x i).trans (apply_iff P m a b h j))

theorem sat_all {k : ℕ} (m : mem y (Pool.domain F)) :
    Sat D g (allAt R k x p) y ↔ ∀ w, mem w (B false) → V (natObj D (num R k)) w w →
      ∀ z, Write B F y x w z → Sat D g p z := by
  let a := imp R (Rel R (num R k) x x) p
  change Sat D g (neg R (ex R (tag false) x (neg R a))) y ↔ _
  rw [E.negation _ _ m,E.quantifier _ _ _ _ m]
  constructor
  · intro h w n v z j
    have r : Sat D g a z := by
      by_contra u
      exact h ⟨z,j.1,j.2.1,(E.negation _ _ j.1).mpr u⟩
    exact (sat_imp E j.1).mp r ((sat_rel P E _ j.1 n n j.2.2 j.2.2).mpr v)
  rintro h ⟨z,n,j,r⟩
  obtain ⟨w,l,d⟩ := P.total n false (nat_mem D x)
  exact (E.negation _ _ n).mp r ((sat_imp E n).mpr (fun v =>
    h w l ((sat_rel P E _ n l l d d).mp v) z ⟨n,j,d⟩))

include T

theorem sat_num (m : mem y (Pool.domain F)) :
    Sat D g (allAt R 0 x p) y ↔ ∀ i z, Write B F y x (T.N i) z → Sat D g p z := by
  rw [sat_all P E m]
  refine ⟨fun h i => h _ (T.num_in i) ((T.gateN _ (T.num_in i)).mpr ⟨i,rfl⟩),?_⟩
  intro h w n d
  obtain ⟨i,rfl⟩ := (T.gateN _ n).mp d
  exact h i

theorem sat_real (m : mem y (Pool.domain F)) :
    Sat D g (allAt R 1 x p) y ↔ ∀ i z, Write B F y x (T.X i) z → Sat D g p z := by
  rw [sat_all P E m]
  refine ⟨fun h i => h _ (T.real i) ((T.gateX _ (T.real i)).mpr ⟨i,rfl⟩),?_⟩
  intro h w n d
  obtain ⟨i,rfl⟩ := (T.gateX _ n).mp d
  exact h i

theorem sat_family (m : mem y (Pool.domain F)) :
    Sat D g (allAt R 2 x p) y ↔
      ∀ f, A.region t f → ∀ z, Write B F y x (T.Y f) z → Sat D g p z := by
  rw [sat_all P E m]
  refine ⟨fun h i j => h _ (T.family i j) ((T.gateY _ (T.family i j)).mpr ⟨i,j,rfl⟩),?_⟩
  intro h w n d
  obtain ⟨i,j,rfl⟩ := (T.gateY _ n).mp d
  exact h i j

theorem sat_top (m : mem y (Pool.domain F)) :
    Sat D g (topAt R x p) y ↔
      ∃ f, A.region t f ∧ ∃ z, Write B F y x (T.Y f) z ∧ Sat D g p z := by
  rw [topAt,E.negation _ _ m,sat_family P E T m]
  constructor
  · intro h
    by_contra no
    exact h fun f n z w => (E.negation _ _ w.1).mpr fun r => no ⟨f,n,z,w,r⟩
  rintro ⟨f,n,z,w,r⟩ h
  exact (E.negation _ _ w.1).mp (h f n z w) r

omit P E T [LinearOrder M.N] [Zero M.N] in
theorem Write.keep {w z : Obj D} (h : Write B F y x w z) (d : x ≠ i)
    (n : mem v (B false)) (l : Pool.look F false y (natObj D i) v) :
    Pool.look F false z (natObj D i) v :=
  (h.2.1 false _ (nat_mem D i) (fun e => d (nat_inj D e.2)) _ n).mp l

end R5NewClock.Proof.Low
