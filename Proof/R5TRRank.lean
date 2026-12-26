import R5TRRankModel
import R5TRRankProfile

/-! First-slot grade equations hold even at nonstandard codes. -/
set_option autoImplicit false
namespace R5TRRank
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Sentence GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive R5UpperSeeds Encodable Denumerable R5WCode TBMS.Native

def firstAddr := encode (([],0,0) : Addr)

theorem rank_zero : rank 0 = 0 := by
  have e : encode Expr.nil = 0 := rfl
  rw [rank,←e,ofNat_encode,grade]; simp [e]

theorem rank_nonzero {x : ℕ} (h : x ≠ 0) :
    rank x = rank (child (Nat.pair x firstAddr)) + 1 := by
  have ne : ofNat Expr x ≠ .nil := by
    intro e; apply h; rw [← encode_ofNat (α := Expr) x,e]; rfl
  rw [rank,grade,dif_neg ne,rank,child,readCell,Nat.unpair_pair,firstAddr,
    ofNat_encode,ofNat_encode]
  rfl

variable {M : Model}

theorem equations (facts : Facts M) (G : Local.Ground M) (x : M.N) :
    let A := G.ar.raw
    (x = G.zero → level.get A x = G.zero) ∧
    (x ≠ G.zero → level.get A x = G.succ
      (level.get A (down.get A (G.pack x (num A firstAddr))))) := by
  letI := M.num
  let A := G.ar
  obtain ⟨_,p⟩ := A.model.existsSet
  obtain ⟨ord,z,R,_⟩ := RawModel.of_raw A.raw A.linear A.zero A.succ A.pred (A.model.ti_with p)
  obtain ⟨e₀,e₁,e₂⟩ := History.raw_agree A.raw R.toRaw
  have numEq (k) : num A.raw k = num R.toRaw k := by
    induction k with
    | zero => exact e₀
    | succ k ih => rw [num,num,ih,e₁]
  have zero := Raw.PR.id.eq Raw.PR.zero
  have branch := down.pr.comp (Raw.PR.id.pair (Codes.numeral firstAddr))
  have law := (zero.imp (level.pr.eq Raw.PR.zero)).and
    (zero.neg.imp (level.pr.eq (level.pr.comp branch).succ))
  have v := transfer facts R law (by
    intro i
    simp only [Reader.exact]
    rw [show num RawModel.standardModel.toRaw firstAddr = firstAddr from num_nat _]
    exact ⟨fun e => e.symm ▸ rank_zero,fun h => rank_nonzero h⟩) x
  dsimp only [Local.Ground.zero,Local.Ground.succ,Local.Ground.pack]
  rw [level.agree G.ar.raw R.toRaw,down.agree G.ar.raw R.toRaw]
  simp only [A] at numEq e₀ e₁ e₂
  rw [numEq,e₀,e₁,e₂]
  exact v

end R5TRRank
