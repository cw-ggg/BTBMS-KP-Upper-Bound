import R5TRPhysicalCoverSource
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 3600
namespace R5TRPhysicalCover
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Sentence GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRNest R5TRAlignment
open R5UpperKernel (weak_test)
open R5TRPropagate (limit)
open R4Validity (enc)
open TBMS.Native (Expr)
noncomputable section
section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

def capped (x t n a : N) := program pr_literal R (R.pair x (R.pair t (R.pair n (program pr_number R a))))

def Above (x t n a i Y : N) :=
  exec R R.zero (capped R x t n a) i = R.S Y ∧
    program pr_cmpPair R (R.pair x Y) = num R.toRaw (encode Ordering.lt)

def Check (x t c k m q H a r z : N) :=
  program pr_column R (R.pair x t) = R.S c → k < limit R c →
  cell R x t k (R.S (program pr_number R m)) R.zero →
  cell R x t (R.S k) (R.S q) H → q < program pr_number R a →
  sees R t m → runs R x (R.S k) m r = R.S a →
    Above R x t (R.S k) a (R.left z) (R.right z)
end

theorem checkStd {E : BTBMS.Forest} (h : BTBMS.IsStd E) (t c k m q H a r : ℕ) :
    ∃ z, Check U (encode (enc E)) t c k m q H a r z := by
  unfold Check cell sees runs limit Above capped exec
  simp only [program_std,pair_std,prod_std,zero_std,succ_std,ofNat_encode,ofNat_nat,encode_nat,
    expr_zero,some_iff,num_std,encode_injective.eq_iff ]
  by_contra! bad
  obtain ⟨col,lt,old,new,low,seen,w,_⟩ := bad 0
  obtain ⟨i,Y,fs,cmp⟩ := actual h col lt old new low seen w
  have g := (bad (Nat.pair i (encode Y))).2.2.2.2.2.2.2
  rw [lPair,rPair,ofNat_encode] at g
  exact g fs cmp

variable {M : Model} [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred}

theorem modelCover (facts : Facts M) {x t c k m q H a : M.N} (v : Valid R x)
    (col : program pr_column R (R.pair x t) = R.S c) (lt : k < limit R c)
    (old : cell R x t k (R.S (program pr_number R m)) R.zero)
    (new : cell R x t (R.S k) (R.S q) H) (low : q < program pr_number R a)
    (seen : sees R t m) (path : Arrives R x (R.S k) m a) :
    ∃ i Y, Above R x t (R.S k) a i Y := by
  obtain ⟨b,u,rfl⟩ := v
  obtain ⟨r,w⟩ := path
  let h := Raw.PR.id.left.left.left.left
  let law := (h.rel h weak_test.1).imp (show Raw.PRPred (fun B z =>
    let f := B.left (B.left (B.left z))
    let g := B.right (B.left (B.left z))
    let l := B.right (B.left z)
    Check B (program state_pr B (B.left f)) (B.right f) (B.left (B.left g)) (B.right (B.left g))
      (B.left (B.right g)) (B.right (B.right g)) (B.left (B.left l)) (B.right (B.left l))
      (B.right l) (B.right z)) from by
      dsimp only
      unfold Check cell limit sees runs Above capped exec
      track_pr)
  obtain ⟨z,test⟩ := transferEx facts R law (by
    intro y
    simp only [lPair,rPair,weak_test.exact]
    by_cases valid : weak (U.left (U.left (U.left y))) (U.left (U.left (U.left y)))
    · obtain ⟨E,_,he,_,_⟩ := valid
      rw [program_std,ofNat_nat,encode_nat,readState he]
      obtain ⟨z,test⟩ := checkStd ((R4Forest.Histories.represented _).mpr ⟨_,he⟩)
        (U.right (U.left (U.left y))) (U.left (U.left (U.right (U.left y))))
        (U.right (U.left (U.right (U.left y)))) (U.left (U.right (U.right (U.left y))))
        (U.right (U.right (U.right (U.left y)))) (U.left (U.left (U.right y)))
        (U.right (U.left (U.right y))) (U.right (U.right y))
      exact ⟨z,fun _ => test⟩
    exact ⟨0,fun g => (valid g).elim⟩)
    (R.pair (R.pair (R.pair b t) (R.pair (R.pair c k) (R.pair m q))) (R.pair (R.pair H a) r))
  simp only [R.left_pair,R.right_pair] at test
  exact ⟨_,_,test u col lt old new low seen w⟩
end
end R5TRPhysicalCover
