import R5UpperSeedsTrajectory

/-! Uniform internal operations on the same snoc codes as `moveCode`. -/
set_option autoImplicit false
namespace R5TRTrack
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Sentence GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
noncomputable section

abbrev U := RawModel.standardModel
variable {α β : Type} [Denumerable α] [Primcodable β] {f : α → β}

def program (p : Primrec f) : Raw.Func := (compile
  (Primrec.encode.comp (p.comp (Primrec.ofNat α)))).choose

theorem program_pr (p : Primrec f) : Raw.PR (program p) :=
  (compile (Primrec.encode.comp (p.comp (Primrec.ofNat α)))).choose_spec.1

theorem program_std (p : Primrec f) (i : ℕ) : program p U i = encode (f (ofNat α i)) :=
  (compile (Primrec.encode.comp (p.comp (Primrec.ofNat α)))).choose_spec.2 i

theorem program_app (p : Primrec f) {x : Raw.Func} (h : Raw.PR x) :
    Raw.PR (fun R i => program p R (x R i)) := (program_pr p).comp h

theorem pair_std (a b : ℕ) : U.pair a b = Nat.pair a b := rfl

theorem prod_std {γ δ : Type} [Denumerable γ] [Denumerable δ] (a b : ℕ) :
    ofNat (γ × δ) (Nat.pair a b) = (ofNat γ a, ofNat δ b) := by
  rw [←ofNat_encode (ofNat γ a,ofNat δ b)]
  change _ = ofNat (γ × δ) (Nat.pair (encode (ofNat γ a)) (encode (ofNat δ b)))
  rw [encode_ofNat,encode_ofNat]

theorem zero_std : U.zero = 0 := rfl
theorem succ_std (x) : U.S x = Nat.succ x := rfl
theorem num_std (k) : num U.toRaw k = k := num_nat k

theorem expr_zero : ofNat Expr 0 = .nil := ofNat_encode Expr.nil
theorem col_zero : ofNat Column 0 = .nil := ofNat_encode Column.nil
theorem list_zero {γ : Type} [Denumerable γ] : ofNat (List γ) 0 = [] := ofNat_encode ([] : List γ)

theorem snoc_std {γ δ : Type} [Denumerable γ] [Denumerable δ] (a b : ℕ) :
    ofNat (List (γ × δ)) (Nat.pair a b + 1) = ofNat (γ × δ) a :: ofNat (List (γ × δ)) b := by
  rw [←ofNat_encode (ofNat (γ × δ) a :: ofNat (List (γ × δ)) b)]
  change _ = ofNat _ (Nat.pair (encode (ofNat (γ × δ) a)) (encode (ofNat (List (γ × δ)) b)) + 1)
  rw [encode_ofNat,encode_ofNat]

macro "track_pr" : tactic => `(tactic| repeat' first
  | apply Raw.PRPred.and | apply Raw.PRPred.or | apply Raw.PRPred.neg | apply Raw.PRPred.imp | apply Raw.PRPred.iff
  | apply Raw.PR.eq | apply Raw.PR.lt | apply program_app
  | apply Raw.PR.pair | apply Raw.PR.succ | apply Raw.PR.left | apply Raw.PR.right
  | exact Raw.PR.zero | exact Raw.PR.id | apply Codes.numeral)

macro "track_std" : tactic => `(tactic| simp only [program_std,pair_std,prod_std,zero_std,
  succ_std,num_std,ofNat_encode,ofNat_nat,encode_ofNat,expr_zero,col_zero,list_zero])

end
end R5TRTrack
