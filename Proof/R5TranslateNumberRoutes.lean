import R5TranslateNumberFuel
import R5TranslateProgram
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
open R5TranslateImp (Graphs tests Shared by_number prog)
open R5TranslateEnd (env labels)
open R5TranslateSymbols (ruleFor Named P fuel)
variable {R J} {d e : N L} (A : AtomRule (inL V))
  (g : Graphs J (tests fuel d e)) (s : Shared J (tests fuel d e))

include g s

theorem named (R : RawModel (E L)) (k : ℕ) :
    AtomAt J (ruleFor J R A d e) (env R d e k) (labels F (tests fuel d e) k) := by
  intro n i j f v x y a mv sub len xi yj
  have t := R5TranslateSymbols.compatible R J (R5TranslateSymbols.faithful R) s
  have b := R5TranslateSymbols.recover_atom J R A t a
  obtain ⟨_,_,_,rng⟩ := (F.row.1.1 _).mp mv
  exact (R5TranslateImp.atom_iff J g b mv sub len (x:=⟨_,rng _ _ xi⟩) (y:=⟨_,rng _ _ yj⟩) xi yj).2

theorem tags (R : RawModel (E L)) : Tags R J (ruleFor J R A d e) := by
  constructor
  · intro b
    cases b
    · exact named A g s R 0
    exact named A g s R 1
  exact named A g s R 3

theorem program_name (R : RawModel (E L)) (k : ℕ) :
    Form.Atom R J (ruleFor J R A d e) P (prog R d e k) := by
  have t : AtomAt J _ _ _ := named A g s R (k+5)
  rw [R5TranslateImp.program_tag] at t
  change AtomAt _ _ _ (fun x y => ∃ i j : N L, i.val=x ∧ j.val=y ∧ tests fuel d e k i j) at t
  rw [by_number R (R5TranslateSymbols.correct_P R)] at t
  exact @t

/-- 目录外程序不要求与其他号异义。只排除数码重合的情形。 -/
def Outside (R : RawModel (E L)) (J : F.Context G) (A : AtomRule (inL V)) (d e k : N L) :=
  (∀ i, k ≠ prog R d e i) → Form.Atom R J A P k

theorem route (R : RawModel (E L)) (k : N L) :
    Form.Atom R J (ruleFor J R A d e) P k ↔ Outside R J A d e k := by
  have no (h : ∀ i, k ≠ prog R d e i) : ¬Named (env R d e) 9 (mark R k).val := by
    rintro ⟨i,_,t⟩
    have eq : mark R k = env R d e i := Subtype.ext t
    by_cases u : i < 5
    · rw [env,if_pos u] at eq; exact R5TranslateImp.small_ne R u k eq.symm
    obtain ⟨j,rfl⟩ : ∃ j, i=j+5 := ⟨i-5,by omega⟩
    rw [R5TranslateImp.program_tag] at eq
    exact h j (by simpa only [mark,R.succ_injective.eq_iff] using eq)
  constructor
  · intro a h _ _ _ _ _ _ _ r
    exact a ((R5TranslateSymbols.elsewhere (no h)).mpr r)
  intro a
  by_cases e' : ∃ i, k = prog R d e i
  · obtain ⟨i,rfl⟩ := e'; exact program_name A g s R i
  have h := not_exists.mp e'
  intro r
  exact a h ((R5TranslateSymbols.elsewhere (no h)).mp r)

end
end R5TranslateNumber
