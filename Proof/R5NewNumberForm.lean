import R5NewNumberRead

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewNumber
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj R5UpperTranslation
open OneY.PairPTO.ACA (RawModel)
open R5NewClock.Proof R5NewClock.Proof.Pool R5TranslateVerified
open R5TranslateEnd (mark)
variable {M : Model} [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred}
    {D : Basis M} [OrderedBasis D] {W : Scope D} {A : Frame W}
    {B F : Bool → Obj D} {V : Obj D → Obj D → Obj D → Prop} {L : Obj D → Obj D → Prop}
    {g : Obj D} {p q x y k : M.N}

open OneY.PairPTO.ACA.Second
open R5TranslateNumber (Form)
open R5TranslateNumber.Form (arr iff' every all some fixed)
namespace Eval
variable (R B V) (z : M.N)
open R5TranslateNumber.Form

noncomputable def eval : Form → Env M D → Prop
  | .eqn x y,ρ => ρ false (x.eval R z) = ρ false (y.eval R z)
  | .rel k x y,ρ => V (natObj D (mark R (k.eval R z))) (ρ false (num R x)) (ρ false (num R y))
  | .flex k x y,ρ => V (natObj D (mark R (k.eval R z))) (ρ false (x.eval R z)) (ρ false (y.eval R z))
  | .mem x y,ρ => V (natObj D (num R 3)) (ρ false (x.eval R z)) (ρ true (y.eval R z))
  | .nt p,ρ => ¬eval p ρ
  | .con p q,ρ => eval p ρ ∧ eval q ρ
  | .ex s x p,ρ => ∃ y, Gate R B V s y ∧ eval p (push ρ s (x.eval R z) y)


variable {R B V z}

theorem read (P : Pool W B F) (E : Table R A B F g V L) (p : Form) :
    Read R B F g (p.code.eval R z) (eval R B V z p) := by
  induction p with
  | eqn x y => exact R5NewNumber.eqn P E
  | rel k x y | flex k x y => exact R5NewNumber.rel P E
  | mem x y => exact member P E
  | nt _ ih => exact R5NewNumber.nt E ih
  | con _ _ ih jh => exact both E ih jh
  | ex s x _ ih =>
    cases s
    · exact R5NewNumber.bind P E false (x:=x.eval R z) ih
    exact R5NewNumber.bind P E true (x:=x.eval R z) ih

variable (R B V z) (ρ : Env M D)

theorem arr_iff (p q : Form) : eval R B V z (arr p q) ρ ↔ (eval R B V z p ρ → eval R B V z q ρ) := by
  simp only [arr,eval,not_and,not_not]

theorem both_iff (p q : Form) : eval R B V z (iff' p q) ρ ↔ (eval R B V z p ρ ↔ eval R B V z q ρ) := by
  rw [R5TranslateNumber.Form.iff',eval,arr_iff,arr_iff]; exact iff_iff_implies_and_implies.symm

theorem every_iff (s : Bool) (x : T) (p : Form) : eval R B V z (every s x p) ρ ↔
    ∀ y, Gate R B V s y → eval R B V z p (push ρ s (x.eval R z) y) := by
  simp only [every,eval,not_exists,not_and,not_not]

variable {R B V} (t : Tags R A B V)

theorem gateN (w : Obj D) : Gate R B V false w ↔ ∃ i, w=t.N i := by
  constructor
  · exact fun h => (t.gateN _ h.1).mp h.2
  rintro ⟨i,rfl⟩
  exact ⟨t.num_in i,(t.gateN _ (t.num_in i)).mpr ⟨_,rfl⟩⟩

theorem gateX (w : Obj D) : Gate R B V true w ↔ ∃ i, w=t.X i := by
  constructor
  · exact fun h => (t.gateX _ h.1).mp h.2
  rintro ⟨i,rfl⟩
  exact ⟨t.real i,(t.gateX _ (t.real i)).mpr ⟨_,rfl⟩⟩

theorem all_iff (i : ℕ) (p : Form) : eval R B V z (all i p) ρ ↔
    ∀ y : M.N, eval R B V z p (push ρ false (num R i) (t.N y)) := by
  rw [R5TranslateNumber.Form.all,every_iff]
  exact ⟨fun h y => h _ ((gateN t _).mpr ⟨_,rfl⟩),fun h y m => by
    obtain ⟨j,rfl⟩ := (gateN t _).mp m; exact h j⟩

theorem some_iff (i : ℕ) (p : Form) : eval R B V z (some i p) ρ ↔
    ∃ y : M.N, eval R B V z p (push ρ false (num R i) (t.N y)) := by
  rw [R5TranslateNumber.Form.some,eval]
  simp only [gateN t]
  exact ⟨fun ⟨_,⟨i,rfl⟩,a⟩ => ⟨i,a⟩,fun ⟨i,a⟩ => ⟨_,⟨i,rfl⟩,a⟩⟩

theorem pairLaw (R : RawModel M.pred) (A : Frame W) : R5TranslateLeaves.PairLaw R := by
  letI := A.view.num
  obtain ⟨a,_,_,_,_,p⟩ := A.numeric.pa
  rwa [R5TranslateLeaves.raw_unique a R.toRaw] at p

theorem std (k : ℕ) (i j : M.N) : V (natObj D (mark R (num R k))) (t.N i) (t.N j) ↔ M.pred k i j :=
  (t.run _ _ _).trans (R5TranslateEval.agrees R (pairLaw R A) k i j)

end Eval
end R5NewNumber
