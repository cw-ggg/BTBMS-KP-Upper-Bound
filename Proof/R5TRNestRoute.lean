import R5TRNestAdvance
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
open R5UpperKernel (weak_test)
open R5TRPropagate (limit)
section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

def runs (x n a r : N) := program pr_walk R (R.pair (R.pair (R.pair x n) a) r)

def sees (t a : N) := program pr_resolve R (R.pair t (program pr_number R a)) = R.S a

def RouteTest (x t c n a b H J r : N) :=
  program pr_column R (R.pair x t) = R.S c → n < limit R c →
  cell R x t n (R.S (program pr_number R a)) H →
  cell R x t (R.S n) (R.S (program pr_number R b)) J →
  sees R t a → sees R t b → runs R x (R.S n) a r = R.S b
end

theorem routeStd {E : BTBMS.Forest} (v : BTBMS.Scan.InL E) (t c n a b H J : ℕ) :
    ∃ r, RouteTest U (encode (enc E)) t c n a b H J r := by
  unfold RouteTest sees runs cell limit
  simp only [program_std,pair_std,prod_std,succ_std,ofNat_encode,ofNat_nat,
    encode_nat,some_iff]
  by_contra! h
  obtain ⟨u,l,i,j,p,q,_⟩ := h 0
  obtain ⟨r,w⟩ := advance v u l i j p q
  exact (h r).2.2.2.2.2.2 w

variable {M : Model} [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred}

theorem route (facts : Facts M) {x t c n a b H J : M.N} (valid : Valid R x)
    (col : program pr_column R (R.pair x t) = R.S c) (lt : n < limit R c)
    (h : cell R x t n (R.S (program pr_number R a)) H)
    (g : cell R x t (R.S n) (R.S (program pr_number R b)) J)
    (p : sees R t a) (q : sees R t b) : ∃ r, runs R x (R.S n) a r = R.S b := by
  obtain ⟨y,u,rfl⟩ := valid
  let z := Raw.PR.id.left.left.left.left
  let law := (z.rel z weak_test.1).imp (show Raw.PRPred (fun B w =>
    let i := B.left (B.left (B.left w))
    let j := B.right (B.left (B.left w))
    let k := B.right (B.left w)
    RouteTest B (program state_pr B (B.left i)) (B.right i) (B.left j) (B.right j)
      (B.left (B.left k)) (B.right (B.left k)) (B.left (B.right k)) (B.right (B.right k))
      (B.right w)) from by dsimp only; unfold RouteTest sees runs cell limit; track_pr)
  obtain ⟨r,o⟩ := transferEx facts R law (by
    intro w
    simp only [lPair,rPair,weak_test.exact]
    by_cases ok : weak (U.left (U.left (U.left w))) (U.left (U.left (U.left w)))
    · obtain ⟨E,_,he,_,_⟩ := ok
      rw [program_std,ofNat_nat,encode_nat,readState he]
      obtain ⟨r,z'⟩ := routeStd (BTBMS.Closure.std_inL ((R4Forest.Histories.represented _).mpr ⟨_,he⟩))
        (U.right (U.left (U.left w))) (U.left (U.right (U.left w))) (U.right (U.right (U.left w)))
        (U.left (U.left (U.right w))) (U.right (U.left (U.right w)))
        (U.left (U.right (U.right w))) (U.right (U.right (U.right w)))
      exact ⟨r,fun _ => z'⟩
    exact ⟨0,fun e => (ok e).elim⟩)
    (R.pair (R.pair (R.pair y t) (R.pair c n)) (R.pair (R.pair a b) (R.pair H J)))
  simp only [R.left_pair,R.right_pair] at o
  exact ⟨r,o u col lt h g p q⟩
end
end R5TRNest
