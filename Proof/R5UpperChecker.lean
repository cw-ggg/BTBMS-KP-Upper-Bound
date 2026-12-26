import R5UpperCheckerRows

/-! 证明码只存末行参数与在先行，末句必须由外给的 d 和 r 重新构造。 -/
set_option autoImplicit false
namespace R5UpperChecker
open OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain (S)
open R5AdmissibleRoot (Checker Proofs NoPath)
open Encodable
noncomputable section

abbrev Payload := Aux × Rows

def payload (n : ℕ) : Payload :=
  (decode n).getD ((0,0,.eq 0 0,.eq 0 0),[])

def rows (n e : ℕ) : Rows := (last e,(payload n).1)::(payload n).2

def verify (n e : ℕ) := encode (payload n) = n ∧ Checked (rows n e)

theorem pr_payload : Primrec payload :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const _)

theorem pr_verify : PrimrecRel verify := by
  have h := pr_payload.comp (Primrec.fst (α:=ℕ) (β:=ℕ))
  exact (Primrec.eq.comp (Primrec.encode.comp h) Primrec.fst).and
    (pr_checked.comp (Primrec.list_cons.comp ((pr_last.comp Primrec.snd).pair (Primrec.fst.comp h))
      (Primrec.snd.comp h)))

def checker : Checker := ⟨verify,pr_verify⟩

theorem verify_encode (a : Aux) (l : Rows) (e : ℕ) :
    checker.verify (encode (a,l)) e ↔ Checked ((last e,a)::l) := by
  simp [checker,verify,rows,payload]

theorem accepts_iff (e : ℕ) : (∃ n, checker.verify n e) ↔
    Derives (calculus base woAll) S (last e) := by
  rw [← has_iff]
  constructor
  · rintro ⟨n,h⟩
    exact ⟨(payload n).1,(payload n).2,h.2⟩
  rintro ⟨a,l,h⟩
  exact ⟨_,(verify_encode a l e).mpr h⟩

theorem proofs : Proofs checker S := by
  intro d r
  rw [accepts_iff,last_pair]

end
end R5UpperChecker
