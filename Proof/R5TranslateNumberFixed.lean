import R5TranslateNumberForm
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5TranslateNumber
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation R5TranslateVerified
open R5TranslateEnd (mark digits)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
  [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L))
  {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)
open OneY.PairPTO.ACA.Second
open R5TranslatePool (Diagram AtomRule)
open R5UpperChecker (checker)
open R5TranslateRows (Decoder)
open Function
namespace Form
variable (P : Machine.Parts checker) (z : N L)

noncomputable def Matches : Formula → Prop
  | .eq _ _ | .mem _ _ => True
  | .rel k _ _ => R5TranslateImp.runs (L:=L) (Fuel P) (num R k) = E L k
  | .neg p | .ex _ p | .exSet _ p => Matches p
  | .and p q => Matches p ∧ Matches q

variable (F : R5UpperTruth.Frame L)

theorem fixed_eval (p : Formula) (σ : Env L) (ρ : ℕ → N L) (η : ℕ → N L → Prop)
    (match' : Matches R P p)
    (h : ∀i, p.free false i → σ false (num R i)=(ρ i).val)
    (u : ∀i, p.free true i → Reduct.read L.source (σ true (num R i))=η i) :
    eval R P z F (fixed p) σ ↔ p.Real (E L) (Reals L.source) ρ η := by
  induction p generalizing σ ρ η with
  | eq i j =>
    change σ false (num R i) = σ false (num R j) ↔ ρ i=ρ j
    rw [h _ ⟨rfl,.inl rfl⟩,h _ ⟨rfl,.inr rfl⟩,Subtype.val_inj]
  | rel k i j =>
    change runAt P (num R k) (σ false (num R i)) (σ false (num R j)) ↔ E L k (ρ i) (ρ j)
    rw [h _ ⟨rfl,.inl rfl⟩,h _ ⟨rfl,.inr rfl⟩,run_num,show _ = E L k from match']
  | mem i j =>
    change Mem (inL V) (σ false (num R i)) (σ true (num R j)) ↔ η j (ρ i)
    rw [h i rfl,← u j rfl]; rfl
  | neg p ih => exact not_congr (ih σ ρ η match' h u)
  | and p q ih jh =>
    exact and_congr
      (ih σ ρ η match'.1 (fun i k => h i (.inl k)) (fun i k => u i (.inl k)))
      (jh σ ρ η match'.2 (fun i k => h i (.inr k)) (fun i k => u i (.inr k)))
  | ex i p ih =>
    rw [fixed,some_iff,Formula.Real]
    refine exists_congr fun a => ih _ _ _ match' ?_ ?_
    · intro j f
      by_cases e : j=i
      · subst j; simp [push]
      simp [push,(digits R).eq_iff,e,h j ⟨fun _ => e,f⟩]
    intro j f
    simpa only [push,Bool.true_eq_false,false_and,↓reduceIte] using u j ⟨by simp,f⟩
  | exSet i p ih =>
    have step (y) := ih (push σ true (num R i) y) ρ (update η i (Reduct.read L.source y)) match'
      (by
        intro j f
        simpa only [push,Bool.false_eq_true,false_and,↓reduceIte] using h j ⟨by simp,f⟩)
      (by
        intro j f
        by_cases e : j=i
        · subst j; simp [push]
        simp [push,(digits R).eq_iff,e,u j ⟨fun _ => e,f⟩])
    rw [fixed,eval,Formula.Real]
    constructor
    · rintro ⟨y,m,t⟩
      exact ⟨_,⟨_,(F.shared _).mp m,rfl⟩,(step y).mp t⟩
    rintro ⟨_,⟨y,m,rfl⟩,t⟩
    exact ⟨y,(F.shared _).mpr m,(step y).mpr t⟩

def Closed (p : Formula) := ∀ s i, ¬p.free s i

theorem fixed_true {p : Formula} (m : Matches R P p) (c : Closed p)
    (valid : Valid (E L) (Reals L.source) p) (ρ : Env L) : eval R P z F (fixed p) ρ := by
  let a := Reduct.read L.source L.H.natural
  have h : Reals L.source a := ⟨_,fun _ u => u,rfl⟩
  exact (fixed_eval R P z F p ρ (fun _ => z) (fun _ => a) m
    (fun _ u => (c _ _ u).elim) (fun _ u => (c _ _ u).elim)).mpr (valid _ _ (fun _ => h))
end Form
end
end R5TranslateNumber
