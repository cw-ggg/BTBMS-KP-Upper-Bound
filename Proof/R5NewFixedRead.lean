import R5NewFixedSlots

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewClock.Proof.Low.Fixed
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation R5TranslateVerified
open R5TranslateLow
open R5UpperChecker (emit put)
open GapStudy.RealClock.Syntax (clock cut edge)
variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    {D : Basis M} [OrderedBasis D] {W : Scope D} {A : Frame W}
    {B F : Bool → Obj D} {V : Obj D → Obj D → Obj D → Prop} {t : Obj D}
    {L : Obj D → Obj D → Prop} {y g u v : Obj D} {p q x i : M.N}
variable {R} (P : Pool W B F) (w : W.has g)
    (E : Equations R (Pool.domain F) g (atoms R A B F V L) (Pool.change B F))
    (T : Tags R A B V t) {d e n b : M.N} {ρ : ThreeSort.Env A.view}

/-- 在包含非标准参数的赋值中，按固定原式外形逐层读值。 -/
def Means (g : Obj D) (p : M.N) (Q : ThreeSort.Env A.view → Prop) :=
  ∀ {e y ρ}, ReadsAt T F e p y ρ → (Sat D g (code R e p) y ↔ Q ρ)

namespace Means
variable {Q U : ThreeSort.Env A.view → Prop} {T : Tags R A B V t}
include E

theorem negative (h : Means (F:=F) T g p Q) :
    Means (F:=F) T g (neg R p) (fun ρ => ¬Q ρ) := by
  intro e y ρ a
  rw [a.call.neg.2,E.negation _ _ a.row]
  exact not_congr (h a.negative)

theorem conjunction (h : Means (F:=F) T g p Q) (k : Means (F:=F) T g q U) :
    Means (F:=F) T g (Con R p q) (fun ρ => Q ρ ∧ U ρ) := by
  intro e y ρ a
  rw [a.call.and.2.2,sat_con E a.row]
  exact and_congr (h a.conjunction.1) (k a.conjunction.2)

include P

theorem allN (h : Means (F:=F) T g q Q) :
    Means (F:=F) T g (ex R 5 R.zero q) (fun ρ => ∀ x, Q (ρ.bind .num x)) := by
  intro e y ρ a
  have b : Binder R 0 (ex R 5 R.zero q) q := .inl ⟨rfl,_,rfl⟩
  obtain ⟨_,⟨_,_,k⟩,_⟩ := quant a.call b
  rw [k.2.2.2.2,sat_num P E T a.row]
  constructor
  · intro s x
    obtain ⟨z,t⟩ := P.write a.row (nat_mem D (fresh R q)) (T.num_in x)
    exact (h (a.number x b t)).mp (s _ _ t)
  exact fun s x z t => (h (a.number x b t)).mpr (s x)

theorem allR (h : Means (F:=F) T g q Q) :
    Means (F:=F) T g (allF R 1 q) (fun ρ => ∀ x, Q (ρ.bind .real x)) := by
  intro e y ρ a
  rw [(a.call.allF (.inl rfl)).2,sat_real P E T a.row]
  constructor
  · intro s x
    obtain ⟨z,t⟩ := P.write a.row (nat_mem D (fresh R q)) (T.real x)
    exact (h (a.real x t)).mp (s _ _ t)
  exact fun s x z t => (h (a.real x t)).mpr (s x)

theorem allTop (h : Means (F:=F) T g q Q) :
    Means (F:=F) T g (allF R 2 q) (fun ρ => ∀ x, A.region t x → Q (ρ.top x)) := by
  intro e y ρ a
  rw [(a.call.allF (.inr rfl)).2,sat_family P E T a.row]
  constructor
  · intro s x m
    obtain ⟨z,t⟩ := P.write a.row (nat_mem D (fresh R q)) (T.family x m)
    exact (h (a.family x m t)).mp (s _ m _ t)
  exact fun s x m z t => (h (a.family x m t)).mpr (s x m)

variable (T : Tags R A B V t) (l m : ℕ)

theorem equal : Means (F:=F) T g (Eqn R (num R l) (num R m)) (fun ρ => ρ.n l=ρ.n m) := by
  intro e y ρ a
  obtain ⟨_,_,_,_,k⟩ := step a.call
  have h := k.1 (R.left_pair _ _)
  simp only [Eqn,R.left_pair,R.right_pair] at h
  rw [Eqn,h.2]
  exact (E.atomic 0 (by decide) _ _ a.row).trans ((atom_eq R A _ _).trans
    ((apply_iff P a.row (T.num_in (ρ.n l)) (T.num_in (ρ.n m))
      (a.slot 0 (by decide) l (inside h.1.2).1).2
      (a.slot 0 (by decide) m (inside h.1.2).2).2).trans T.inj.eq_iff))

theorem member : Means (F:=F) T g (R.pair (num R 2) (R.pair (num R l) (num R m)))
    (fun ρ => A.view.lower (ρ.n l) (ρ.r m)) := by
  intro e y ρ a
  obtain ⟨_,_,_,_,k⟩ := step a.call
  have h := k.2.2.1 (R.left_pair _ _)
  simp only [R.left_pair,R.right_pair] at h
  rw [h.2]
  exact (sat_rel P E _ a.row (T.num_in (ρ.n l)) (T.real (ρ.r m))
    (a.slot 0 (by decide) l (inside h.1.2).1).2
    (a.slot 1 (by decide) m (inside h.1.2).2).2).trans (T.member _ _)

theorem element : Means (F:=F) T g (Rel R R.zero (num R l) (num R m))
    (fun ρ => A.view.upper (ρ.r l) (ρ.f m)) := by
  intro e y ρ a
  obtain ⟨_,_,_,_,k⟩ := step a.call
  have h := k.2.1 (R.left_pair _ _)
  simp only [R5TranslateVerified.Rel,R.left_pair,R.right_pair] at h
  rw [R5TranslateVerified.Rel,h.2.1 trivial]
  have u := a.region m (inside h.1.2).2
  exact (sat_rel P E _ a.row (T.real (ρ.r l)) (T.family (ρ.f m) u)
    (a.slot 1 (by decide) l (inside h.1.2).1).2
    (a.slot 2 le_rfl m (inside h.1.2).2).2).trans (T.upper _ _ u)

theorem relation (j : ℕ) : Means (F:=F) T g (Rel R (R.S (num R j)) (num R l) (num R m))
    (fun ρ => A.view.pred j (ρ.n l) (ρ.n m)) := by
  intro e y ρ a
  obtain ⟨_,_,_,_,k⟩ := step a.call
  have h := k.2.1 (R.left_pair _ _)
  simp only [R5TranslateVerified.Rel,R.left_pair,R.right_pair] at h
  rw [R5TranslateVerified.Rel,h.2.2 (successor_ne R _)]
  have pair : R5TranslateLeaves.PairLaw R := by
    letI := A.view.num
    obtain ⟨r,_,_,_,_,s⟩ := A.numeric.pa
    rwa [R5TranslateLeaves.raw_unique r R.toRaw] at s
  exact (sat_rel P E (R5TranslateEnd.mark R (num R j)) a.row (T.num_in (ρ.n l)) (T.num_in (ρ.n m))
    (a.slot 0 (by decide) l (inside h.1.2).1).2 (a.slot 0 (by decide) m (inside h.1.2).2).2).trans
    ((T.run _ _ _).trans (R5TranslateEval.agrees R pair j _ _))

end Means

include P E T in
theorem finite (p : ThreeSort.Low) : Means (F:=F) T g (raw R (put p)) (fun ρ => p.eval ρ) := by
  induction p with
  | eq i j => exact Means.equal P E T i j
  | rel k i j => exact Means.relation P E T i j k
  | mem i j => exact Means.member P E T i j
  | elem i j => exact Means.element P E T i j
  | neg _ ih => exact Means.negative E ih
  | and _ _ ih jh => exact Means.conjunction E ih jh
  | all k _ ih =>
    cases k
    · exact Means.allN P E ih
    exact Means.allR P E ih

end R5NewClock.Proof.Low.Fixed
