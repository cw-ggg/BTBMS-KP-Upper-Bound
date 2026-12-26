import R5TRAlignmentRecord

/-! A concrete pair of linked slots of the initial seed. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5TRAlignment.Frame
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive R5UpperSeeds R5TRTrack
open R5WCode Encodable Denumerable OmegaY.PTO.Sentence
open BTBMS.Closure (spxSeedH spx_branch)
open R4Validity (enc)
noncomputable section

def outer : Addr := ([],1)
def inner : Addr := ([(1,0)],0)

theorem seedSlots (n : ℕ) :
    slot (enc (BTBMS.seed (n+2))) (outer,0) = some (1,enc (spxSeedH 0 (n+1))) ∧
    slot (enc (BTBMS.seed (n+2))) (inner,0) = some (2,enc (spxSeedH 1 n)) := by
  constructor
  · rw [slot_enc]; rfl
  rw [slot_enc, BTBMS.seed,BTBMS.branch,spx_branch 1 n]; rfl

variable {M : Model} {n : ℕ} {G : Local.Ground M} {path : R5TRClock.Path (n+2) G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R)

theorem seed (facts : Facts M) :
    let s := G.zero
    let a := num R.toRaw (encode outer)
    let b := num R.toRaw (encode inner)
    let H := num R.toRaw (encode (enc (spxSeedH 0 (n+1))))
    let J := num R.toRaw (encode (enc (spxSeedH 1 n)))
    f.At s a s G.one H ∧ (readings path).level H = grade G n ∧
    InHeight R (R.pair a s) b ∧ f.At s b s (R.S G.one) J ∧
    (readings path).level J = num G.ar.raw n ∧ f.Points s b s a := by
  let a := Codes.numeral (encode outer)
  let b := Codes.numeral (encode inner)
  let x := Codes.numeral (start (n+2))
  let H := Codes.numeral (encode (enc (spxSeedH 0 (n+1))))
  let J := Codes.numeral (encode (enc (spxSeedH 1 n)))
  let z := Raw.PR.zero
  let s := a.pair z
  have v := ((program_pr pr_slot).comp (x.pair s)).eq (z.succ.pair H).succ
  have w := ((program_pr pr_slot).comp (x.pair (b.pair z))).eq (z.succ.succ.pair J).succ
  have g := (R5TRRank.level.pr.comp H).eq (Codes.numeral (n+1))
  have j := (R5TRRank.level.pr.comp J).eq (Codes.numeral n)
  have c := ((program_pr pr_heightPath).comp s).eq ((program_pr pr_slice).comp (s.pair b))
  have r := ((program_pr pr_resolve).comp (b.pair z.succ)).eq a.succ
  have proof := transfer facts R (v.and (g.and (c.and (w.and (j.and r))))) (by
    intro y
    simp only [R5TRRank.Reader.exact,program_std,num_std,pair_std,zero_std,succ_std,
      R5UpperSeeds.start,←R4Validity.enc_seed,prod_std,ofNat_encode,ofNat_nat,R5TRRank.read_rank,
      R5TRRank.grade_seed,(seedSlots n).1,(seedSlots n).2]
    exact ⟨rfl,trivial,rfl,rfl,trivial,rfl⟩) R.zero
  have ne (t) : num G.ar.raw t = num R.toRaw t := by
    induction t with
    | zero => exact f.p.zero
    | succ t ih => rw [num,num,ih,f.p.succ]
  dsimp only [At,cell,grade,readings,Points,InHeight]
  rw [f.p.startEq,ne,ne,ne,R5TRRank.level.agree G.ar.raw R.toRaw]
  unfold Local.Ground.one Local.Ground.succ Local.Ground.zero
  rw [f.p.succ,f.p.zero]
  obtain ⟨p,q,l,e,h,y⟩ := proof
  exact ⟨p,q,l,e,h,_,_,e,y⟩

/-- Non-emptiness is independent of the choice of an entrance chart.
This does not assert that the chart selects the initial slot. -/
theorem seedEdges (facts : Facts M) (d e : M.R) :
    let a := num R.toRaw (encode outer)
    let b := num R.toRaw (encode inner)
    let H := num R.toRaw (encode (enc (spxSeedH 0 (n+1))))
    let u := G.pair (G.numeral H) (name G G.zero a G.zero d)
    let t := name G G.zero b G.zero e
    G.edge (f.returns n) u t ∧ G.edge f.residual t (G.numeral (num G.ar.raw n)) := by
  obtain ⟨src,g,c,dst,j,p⟩ := f.seed facts
  exact ⟨(f.returns_iff _ _ _).mpr ⟨_,_,_,_,_,⟨⟨_,_,rfl⟩,_,_,src,g⟩,c,p,_,rfl⟩,
    (f.residualAt dst e _).mpr (congrArg G.numeral j.symm)⟩

end
end R5TRAlignment.Frame
