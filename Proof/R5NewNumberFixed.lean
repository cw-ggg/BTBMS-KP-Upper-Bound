import R5NewNumberForm
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewNumber
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation
open R5NewClock.Proof R5NewClock.Proof.Pool R5TranslateVerified
open R5TranslateEnd (mark)
variable {M : Model} [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred}
    {D : Basis M} [OrderedBasis D] {W : Scope D} {A : Frame W}
    {B F : Bool → Obj D} {V : Obj D → Obj D → Obj D → Prop} {L : Obj D → Obj D → Prop}
    {g : Obj D} {p q x y k : M.N}

open OneY.PairPTO.ACA.Second Function
open R5TranslateNumber.Form (fixed Closed fixed_code)
namespace Eval
variable (t : Tags R A B V) (z : M.N)

theorem fixed_eval (p : Formula) (σ : Env M D) (ρ : ℕ → M.N) (η : ℕ → M.N → Prop)
    (h : ∀ i, p.free false i → σ false (num R i)=t.N (ρ i))
    (u : ∀ i, p.free true i → ∃ r, σ true (num R i)=t.X r ∧ (fun i : M.N => mem (natObj D i) r.val)=η i) :
    eval R B V z (fixed p) σ ↔ p.Real M.pred (Arithmetic.Reals A.view) ρ η := by
  induction p generalizing σ ρ η with
  | eq i j =>
    change σ false (num R i) = σ false (num R j) ↔ ρ i=ρ j
    rw [h _ ⟨rfl,.inl rfl⟩,h _ ⟨rfl,.inr rfl⟩,t.inj.eq_iff]
  | rel k i j =>
    change V (natObj D (mark R (num R k))) (σ false (num R i)) (σ false (num R j)) ↔ M.pred k (ρ i) (ρ j)
    rw [h _ ⟨rfl,.inl rfl⟩,h _ ⟨rfl,.inr rfl⟩,std t]
  | mem i j =>
    obtain ⟨r,a,b⟩ := u j rfl
    change V (natObj D (num R 3)) (σ false (num R i)) (σ true (num R j)) ↔ η j (ρ i)
    rw [h i rfl,a,t.member,← b]
  | neg p ih => exact not_congr (ih σ ρ η h u)
  | and p q ih jh =>
    exact and_congr
      (ih σ ρ η (fun i k => h i (.inl k)) (fun i k => u i (.inl k)))
      (jh σ ρ η (fun i k => h i (.inr k)) (fun i k => u i (.inr k)))
  | ex i p ih =>
    rw [R5TranslateNumber.Form.fixed,some_iff _ _ t]
    erw [Formula.Real]
    refine exists_congr fun a => ih _ _ _ ?_ ?_
    · intro j f
      by_cases e : j=i
      · subst j; simp [push]
      simp [push,(numeral_inj R).eq_iff,e,h j ⟨fun _ => e,f⟩]
    intro j f
    simpa only [push,Bool.true_eq_false,false_and,↓reduceIte] using u j ⟨by simp,f⟩
  | exSet i p ih =>
    have step (y : A.view.R) := ih (push σ true (num R i) (t.X y)) ρ (update η i ((fun i : M.N => mem (natObj D i) y.val)))
      (by
        intro j f
        simpa only [push,Bool.false_eq_true,false_and,↓reduceIte] using h j ⟨by simp,f⟩)
      (by
        intro j f
        by_cases e : j=i
        · subst j; exact ⟨y,by simp [push],by simp⟩
        simpa [push,(numeral_inj R).eq_iff,e] using u j ⟨fun _ => e,f⟩)
    rw [R5TranslateNumber.Form.fixed,eval]
    erw [Formula.Real]
    constructor
    · rintro ⟨v,m,a⟩
      obtain ⟨y,rfl⟩ := (gateX t _).mp m
      exact ⟨_,⟨y,rfl⟩,(step y).mp a⟩
    rintro ⟨_,⟨y,rfl⟩,a⟩
    exact ⟨_,(gateX t _).mpr ⟨y,rfl⟩,(step y).mpr a⟩

include t in
theorem fixed_true {p : Formula} (c : Closed p)
    (valid : Second.Valid M.pred (Arithmetic.Reals A.view) p) (ρ : Env M D) : eval R B V z (fixed p) ρ := by
  obtain ⟨X⟩ := A.view.real
  exact (fixed_eval t z p ρ (fun _ => z) (fun _ => (fun i : M.N => mem (natObj D i) X.val))
    (fun _ u => (c _ _ u).elim) (fun _ u => (c _ _ u).elim)).mpr (valid _ _ (fun _ => ⟨X,rfl⟩))

variable (P : Pool W B F) (E : Table R A B F g V L)
include P E t

theorem fixed_line {p : Formula} (c : Closed p) (v : Second.Valid M.pred (Arithmetic.Reals A.view) p)
    (link : Linked R (T.eval R (T.fixed p) z) q) : R5NewClock.Proof.Valid D (domain F) g q := by
  rw [← fixed_code] at link
  exact closed P E (read P E _) (fixed_true t z c v) link

theorem induction (link : Linked R (T.eval R T.inductionSchema z) q) :
    R5NewClock.Proof.Valid D (domain F) g q :=
  fixed_line t z P E R5TranslateNumber.ind_closed (A.numeric.base _ .induction) link

theorem pair (link : Linked R (T.eval R (T.fixed (liftF PA.axiomPair)) z) q) :
    R5NewClock.Proof.Valid D (domain F) g q :=
  fixed_line t z P E R5TranslateNumber.pair_closed (A.numeric.base _ (.number (.inr rfl))) link

end Eval
end R5NewNumber
