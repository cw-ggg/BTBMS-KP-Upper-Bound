import R5TRNestPath
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 3000
namespace R5TRNest
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Sentence GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRRegistration
open Primrec (fst snd const)
open R4Validity (enc)
open TBMS.Native (Expr)
noncomputable section
open R5UpperKernel (weak_test weakIndex)

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

def ans (x a : N) := program pr_answer R (R.pair x a)
def node (D i : N) := R.lookup (R.pair D i)
def idAt (D i : N) := program pr_number R (node R D i)
def seekAt (D L i : N) := program pr_resolve R (R.pair (node R D L) (idAt R D i)) =
  R.S (node R D i)

def LinkAt (x D i : N) := ans R x (node R D (R.S i)) = R.S (R.S (idAt R D i)) ∧
  seekAt R D (R.S i) i

def Test (x D L j k H i : N) := ans R x (node R D R.zero) = R.zero →
  program pr_slot R (R.pair x (R.pair (node R D L) (R.S j))) = R.S (R.pair k H) →
  (i < L → LinkAt R x D i) → i < L ∧ k = R.S (idAt R D i) ∧ seekAt R D L i
end

theorem testStd {E : BTBMS.Forest} (v : BTBMS.Scan.InL E) (D L j k H : ℕ) :
    ∃ i, Test U (encode (enc E)) D L j k H i := by
  let d (i : ℕ) := ofNat Addr (node U D i)
  have a : ∃ i, answer (enc E) (d 0) = none →
      slot (enc E) (d L,j+1) = some (k,ofNat Expr H) → (i < L → Good E d i) →
      i < L ∧ k = number (d i) + 1 ∧ resolve (d L) (number (d i)) = some (d i) := by
    by_cases z : answer (enc E) (d 0) = none
    · by_cases h : slot (enc E) (d L,j+1) = some (k,ofNat Expr H)
      · by_cases u : ∀ i, i < L → Good E d i
        · obtain ⟨i,g⟩ := native v z u h
          exact ⟨i,fun _ _ _ => g⟩
        obtain ⟨i,r⟩ := not_forall.mp u
        exact ⟨i,fun _ _ b => (r b).elim⟩
      exact ⟨0,fun _ b => (h b).elim⟩
    exact ⟨0,fun b => (z b).elim⟩
  obtain ⟨i,g⟩ := a
  refine ⟨i,?_⟩
  unfold Test LinkAt seekAt idAt ans
  track_std
  simp only [some_iff,prod_std,ofNat_nat,encode_nat]
  have none (o : Option ℕ) : encode o = 0 ↔ o = none := @encode_injective _ _ |>.eq_iff (a:=o) (b:=none)
  rw [none]
  exact g
end
end R5TRNest
