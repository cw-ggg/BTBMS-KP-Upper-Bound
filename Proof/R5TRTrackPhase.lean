import R5TRTrackCopy
set_option autoImplicit false
namespace R5TRTrack
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Sentence GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open Primrec (fst snd const)
open TBMSY.BTBMS.NER.Raw (Focus locate above run splice loop replace retain insertHigh raised)
open scoped R5KProgram
open R5KProgram (pr_run pr_splice pr_loop pr_insert pr_replace pr_retain)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

open TBMSY.BTBMS.NER.Raw (prepend raised_entries)

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)
abbrev insert (r d l fresh s : N) := program pr_insert R
  (R.pair (R.pair r d) (R.pair l (R.pair fresh s)))
abbrev phase (r t c l a s j n : N) := program pr_loop0 R
  (R.pair (fields R r t c l) (R.pair a (R.pair s (R.pair j n))))
abbrev combine (u v : N) := program pr_ofEntries R (program pr_appendC R (R.pair u v))
abbrev cursor (r d u v : N) := program pr_retain R
  (R.pair (R.pair r d) (R.pair u v))
end

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

def Body (r t c l a s j n : N) : Prop :=
  let loopAt := phase R r t c l a s
  let fresh := loopAt (R.S j) n
  let m := sub R t r
  let d := mul R (R.S j) m
  let low := program pr_entries R (raiseC R r (mul R j m) c)
  let out := loopAt j (R.S n)
  loopAt j R.zero = R.zero ∧
    (a = R.zero → out = sn R (combine R low (insert R r d l fresh s)) R.zero) ∧
    (¬a = R.zero → out = sn R (combine R low (high R r d s))
      (program pr_columns R (hole R r d fresh l a)))
end

theorem body {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    (facts : Facts M) (r t c l a s j n : M.N) : Body R r t c l a s j n := by
  have tr := transfer facts R (P := fun B z => Body B
      (B.left z)
      (B.left (B.right z))
      (B.left (B.right (B.right z)))
      (B.left (B.right (B.right (B.right z))))
      (B.left (B.right (B.right (B.right (B.right z)))))
      (B.left (B.right (B.right (B.right (B.right (B.right z))))))
      (B.left (B.right (B.right (B.right (B.right (B.right (B.right z)))))))
      (B.right (B.right (B.right (B.right (B.right (B.right (B.right z))))))))
    (by unfold Body; track_pr) (by
    intro z
    unfold Body
    try dsimp only
    simp only [phase,fields,sub,mul,raiseC,combine,insert,high,hole,sn]
    action_std
    simp only [loop,prepend,focus,raised_entries]
    rw [expr_nil (U.left (U.right (U.right (U.right (U.right z)))))]
    exact ⟨rfl,fun h => by rw [if_pos h]; rfl,fun h => by rw [if_neg h]; rfl⟩)
    (R.pair r (R.pair t (R.pair c (R.pair l (R.pair a (R.pair s (R.pair j n)))))))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

def LastRoot (r d l fresh s c v h : N) : Prop :=
  let row := program pr_ofEntries R s
  let out := insert R r d l fresh s
  let left := high R r d (program pr_entries R c)
  let last := R.pair v (hole R r d fresh (sub R l (R.S R.zero)) h)
  (row = R.zero → out = R.zero) ∧
  (row = cs R c v h → out = program pr_appendC R (R.pair left (sn R last R.zero)))
end

theorem lastRoot {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    (facts : Facts M) (r d l fresh s c v h : M.N) : LastRoot R r d l fresh s c v h := by
  have tr := transfer facts R (P := fun B z => LastRoot B
      (B.left z)
      (B.left (B.right z))
      (B.left (B.right (B.right z)))
      (B.left (B.right (B.right (B.right z))))
      (B.left (B.right (B.right (B.right (B.right z)))))
      (B.left (B.right (B.right (B.right (B.right (B.right z))))))
      (B.left (B.right (B.right (B.right (B.right (B.right (B.right z)))))))
      (B.right (B.right (B.right (B.right (B.right (B.right (B.right z))))))))
    (by unfold LastRoot; track_pr) (by
    intro z
    unfold LastRoot
    try dsimp only
    simp only [insert,high,cs,sn,sub,hole]
    action_std
    simp only [snoc_std,prod_std,ofNat_nat,ofNat_encode,list_zero]
    constructor
    · intro h
      have e := congrArg (ofNat Column) h
      simp only [ofNat_encode,col_zero] at e
      rw [insertHigh,e]; rfl
    · intro he
      have e := congrArg (ofNat Column) he
      simp only [ofNat_encode,col_snoc] at e
      rw [insertHigh,e])
    (R.pair r (R.pair d (R.pair l (R.pair fresh (R.pair s (R.pair c (R.pair v h)))))))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

def CursorStep (r d p h u q k v : N) : Prop :=
  let scan := cursor R r d
  let xs := sn R (R.pair p h) u
  let ys := sn R (R.pair q k) v
  let cmp := program pr_cmpPair R (R.pair (raiseE R r d h) k)
  scan R.zero v = R.zero ∧ scan xs R.zero = xs ∧
  (cmp = num R.toRaw (encode Ordering.lt) → scan xs ys = scan u ys) ∧
  (cmp = num R.toRaw (encode Ordering.eq) → scan xs ys = scan u v) ∧
  (cmp = num R.toRaw (encode Ordering.gt) → scan xs ys = scan xs v)
end

theorem cursorStep {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    (facts : Facts M) (r d p h u q k v : M.N) : CursorStep R r d p h u q k v := by
  have tr := transfer facts R (P := fun B z => CursorStep B
      (B.left z)
      (B.left (B.right z))
      (B.left (B.right (B.right z)))
      (B.left (B.right (B.right (B.right z))))
      (B.left (B.right (B.right (B.right (B.right z)))))
      (B.left (B.right (B.right (B.right (B.right (B.right z))))))
      (B.left (B.right (B.right (B.right (B.right (B.right (B.right z)))))))
      (B.right (B.right (B.right (B.right (B.right (B.right (B.right z))))))))
    (by unfold CursorStep; track_pr) (by
    intro z
    unfold CursorStep
    try dsimp only
    simp only [cursor,sn,raiseE]
    action_std
    simp only [snoc_std,prod_std,ofNat_nat,encode_injective.eq_iff]
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [retain]; rfl
    · rw [retain,encode_list_cons,encode_prod_val,encode_nat,encode_ofNat,encode_ofNat]
    all_goals intro h; rw [retain,h])
    (R.pair r (R.pair d (R.pair p (R.pair h (R.pair u (R.pair q (R.pair k v)))))))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr

end
end R5TRTrack
