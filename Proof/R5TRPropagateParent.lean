import R5TRPropagateNaked

/-! Condition H at the first newly consumed empty height. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TRPropagate
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Arithmetic OmegaY.PTO.Sentence
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment
open Primrec (fst snd const)
open TBMSY.BTBMS.NER.Raw (retain)
open scoped R5KProgram
noncomputable section
open R5UpperKernel (weak_test weakIndex)
open R4Validity (enc)

theorem nextNat {E : BTBMS.Forest} (h : BTBMS.Scan.CondH E) (a : R5TRTrack.Addr) (j p q : ℕ) (H : Expr)
    (e : slot (enc E) (a,j) = some (p,Expr.nil)) (g : slot (enc E) (a,j+1) = some (q,H)) :
    q < p ∨ (q = p ∧ H = Expr.nil) := by
  rw [slot_enc,Option.map_eq_some_iff] at e g
  obtain ⟨⟨u,x⟩,s,t⟩ := e
  obtain ⟨⟨v,y⟩,r,m⟩ := g
  obtain ⟨_,hc,_⟩ := BTBMS.Tree.colAt_of_entryAt s
  have mem := (BTBMS.Tree.mem_colAddrs_iff E _).mpr (by rw [hc]; rfl)
  simp only [BTBMS.Tree.entryAt,hc,Option.bind_some] at s r
  have z := h _ mem j (u,x) (v,y) (by rw [hc]; exact s) (by rw [hc]; exact r)
  simp only [R4Validity.cell,Prod.mk.injEq] at t m
  have xe := R4Validity.enc_injective (t.2.trans R4Validity.enc_empty.symm)
  rcases z with l|⟨l,w⟩
  · exact .inl (by rw [←m.1,←t.1]; exact Nat.succ_lt_succ l)
  refine .inr ⟨by rw [←m.1,←t.1]; exact congrArg Nat.succ l,?_⟩
  change y ≤ x at w
  have ye : y = BTBMS.Tree.empty := by
    rw [xe] at w
    exact Classical.byContradiction fun ne => (not_lt.mpr w) (BTBMS.Forest.empty_lt ne)
  rw [←m.2,ye,R4Validity.enc_empty]

variable {M : Model} [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred}
  {m : ℕ} {G : Ground M} {path : R5TRClock.Path m G} (f : Frame path R)

theorem nextParent (facts : Facts M) {i a j p q H : M.N}
    (e : f.At i a j p R.zero) (g : f.At i a (R.S j) q H) :
    q < p ∨ (q = p ∧ H = R.zero) := by
  obtain ⟨u,w,t⟩ := f.p.valid i
  let b := Raw.PR.id.left
  let v := Raw.PR.id.right
  let src := (program_pr state_pr).comp b.left
  let atOld := (program_pr pr_slot).comp (src.pair b.right)
  let atNew := (program_pr pr_slot).comp (src.pair (b.right.left.pair b.right.right.succ))
  let law := (b.left.rel b.left weak_test.1).imp
    ((atOld.eq (v.left.pair Raw.PR.zero).succ).imp ((atNew.eq v.right.succ).imp
      ((v.right.left.lt v.left).or ((v.right.left.eq v.left).and (v.right.right.eq Raw.PR.zero)))))
  have out := transfer facts R law (by
    intro z
    simp only [weak_test.exact]
    intro ok
    obtain ⟨E,_,he,_,_⟩ := ok
    have h := (BTBMS.Closure.std_inL ((R4Forest.Histories.represented _).mpr ⟨_,he⟩)).2.2.1
    track_std
    simp only [readState he,encode_nat,ofNat_encode,some_iff,prod_std,ofNat_nat,expr_zero]
    rw [unpair (α:=R5TRTrack.Addr) (β:=ℕ),unpair (α:=ℕ) (β:=Expr),expr_nil]
    simp only [ofNat_nat]
    exact nextNat h _ _ _ _ _)
    (R.pair (R.pair u (R.pair a j)) (R.pair p (R.pair q H)))
  simp only [R.left_pair,R.right_pair,t] at out
  exact out w e g

end
end R5TRPropagate
