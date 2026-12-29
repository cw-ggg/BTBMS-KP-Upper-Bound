import R5NewSmallHull
import R5NewModesDest

/-! 概括和时钟各自的外层覆盖。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewClock.Proof.Low.Small
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation
open R5TranslateVerified (Eqn Rel Con)
open R5NewAtoms
variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    {D : Basis M} [OrderedBasis D] {W : Scope D} (A : Frame W)
    {X : Type} {τ : Input D X} {f g i z : X → Obj D}
open R5TranslateLow
variable {R A} {H : Ground A.view} {K : Space D} {t u y z v g : Obj D}
    {B F : Bool → Obj D} {L : Obj D → Obj D → Prop} {b p : M.N}

omit [LinearOrder M.N] [Zero M.N] in
theorem back {a i : M.N} (d : a ≠ i) (m : mem v (B false)) {w : Obj D}
    (s : Write B F y a w z) (r : Pool.look F false z (natObj D i) v) :
    Pool.look F false y (natObj D i) v :=
  (s.2.1 false _ (nat_mem D i) (fun e => d (nat_inj D e.2)) _ m).mpr r

variable (h : Cut.Hull A H K u t) (ready : Ready R A H t) (s : Schemas W 1)
    (d : B false = base R A t) (P : Pool W B F)
    (wg : W.has g) (E : Equations R (Pool.domain F) g (atoms R A B F (V R A t) L) (Pool.change B F))

variable {r o a c f w : Obj D} {x j k l : M.N}
include P in
theorem ca_override (m : ∀ i v, Pool.look F false y i v ↔ At r i v)
    (m₀ : Write B F y R.zero w a) {n : ℕ} (m₁ : Write B F a x (tagged R n c) z)
    (hj : R.zero < j) (q : mem v (B false)) (b : Pool.look F false z (natObj D j) v) :
    override R (((pack R r R.zero R.zero x n,o),o),c) (natObj D j) v := by
  unfold override pack
  dsimp only
  by_cases e : j=x
  · subst j
    rw [if_pos rfl]
    exact P.unique m₁.1 b m₁.2.2
  rw [if_neg (fun h => e (nat_inj D h)),if_neg (fun h => hj.ne' (nat_inj D h)),
    if_neg (fun h => hj.ne' (nat_inj D h))]
  exact (m _ _).mp (back hj.ne q m₀ (back (Ne.symm e) q m₁ b))

include P in
theorem clock_override {i₀ h₀ x₀ : Obj D} (m : ∀ i v, Pool.look F false y i v ↔ At r i v)
    (m₀ : Write B F y l f a) (m₁ : Write B F a k (tagged R 1 i₀) c)
    (m₂ : Write B F c j (tagged R 2 h₀) w) (m₃ : Write B F w x (tagged R 1 x₀) z)
    {i : M.N} (jk : j ≠ k) (hl : i ≠ l) (q : mem v (B false)) (b : Pool.look F false z (natObj D i) v) :
    override R (((pack R r j k x 1,h₀),i₀),x₀) (natObj D i) v := by
  unfold override pack
  dsimp only
  by_cases e : i=x
  · subst i
    rw [if_pos rfl]
    exact P.unique m₃.1 b m₃.2.2
  rw [if_neg (fun h => e (nat_inj D h))]
  have u := back (Ne.symm e) q m₃ b
  by_cases t : i=k
  · subst i
    rw [if_pos rfl]
    exact P.unique m₁.1 (back jk q m₂ u) m₁.2.2
  rw [if_neg (fun h => t (nat_inj D h))]
  by_cases n : i=j
  · subst i
    rw [if_pos rfl]
    exact P.unique m₂.1 u m₂.2.2
  rw [if_neg (fun h => n (nat_inj D h))]
  exact (m _ _).mp (back (Ne.symm hl) q m₀ (back (Ne.symm t) q m₁ (back (Ne.symm n) q m₂ u)))

end R5NewClock.Proof.Low.Small
