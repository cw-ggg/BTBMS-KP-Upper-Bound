import R5TRNeighborsCopy
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 3000
namespace R5TRNeighbors
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback
open Primrec (fst snd const)
noncomputable section
open R5TRSplit
open GapStudy.ThreeSort.Local R5TRClock R5TRAlignment.Frame R5TRRegistration R5TRFibres
open R5TRPropagate (Window)
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R) {D : Frozen G}
  {W : Window G} {F : M.F} {p q x y : M.R} {n : ℕ} {i a H b J j l r k s t d z : M.N}

open scoped Classical

def tint (D : Frozen G) (R : RawModel M.pred) (p : M.R) (a l k : M.N) :=
    if k < owner R a then G.pair (G.numeral G.zero) (G.col (D.data p) k) else
    embed G (shiftBy G R l (field R k a))

def Paint (D : Frozen G) (R : RawModel M.pred) (p : M.R) (a l H : M.N) (x : M.R) :=
  ∀ i, recolor R G l (D.letter R p a H i) (G.col x i)

include f in
theorem pigmentAt (facts : Facts M) (h : recolor R G l (D.letter R p a H i) x)
    (v : raw R H i = R.S (R.S k)) : x = embed G (embed G (tint D R p a l k)) := by
  have diff (n) : program Frozen.pr_diff R (R.pair (R.S (R.S n)) (R.S (R.S R.zero))) = n :=
    transfer facts R (P:=fun B z => program Frozen.pr_diff B
      (B.pair (B.S (B.S z)) (B.S (B.S B.zero))) = z) (by track_pr) (by intro z; action_std; omega) n
  have ne (n) : R.S n ≠ R.zero := by
    rw [R.z,R.s]; exact ((R.M.zero _).trans_lt (R.M.lt_next _)).ne'
  refine ((changeAt D f facts l).one _ (D.letterMem R p a H i)).unique h ?_
  unfold Frozen.letter Ground.one Ground.pack Ground.succ Ground.zero
  dsimp only
  unfold raw at v
  rw [f.p.pack,f.p.succ,f.p.zero,v,if_neg (ne _),if_neg (fun p => ne _ (R.succ_injective p)),diff]
  refine .inr ⟨_,_,rfl,rfl,.inr ⟨_,_,rfl,rfl,?_⟩⟩
  unfold tint owner
  rw [R.less]
  split
  · exact .inl ⟨G.col (D.data p) k,by rw [Ground.zero,f.p.zero],by rw [Ground.zero,f.p.zero]⟩
  exact .inr ⟨_,_,rfl,rfl,_,rfl,rfl⟩

include f in
theorem pigment (facts : Facts M) (h : Paint D R p a l H x)
    (v : raw R H i = R.S (R.S k)) : G.col x i = embed G (embed G (tint D R p a l k)) :=
  pigmentAt f facts (h i) v

section
variable {N : Type} [LinearOrder N] [Zero N] {P : ℕ → N → N → Prop} (B : RawModel P)

def Adjust (a l r k : N) :=
  let u := owner B a
  let k' := R5TRTrack.shift B (pivot B a l) (sub B r l) k
  let m := program Frozen.pr_diff B (B.pair k u)
  let n := program Frozen.pr_diff B (B.pair k' u)
  ¬r < l → (k < u → k' = k) ∧ (¬k < u → ¬k' < u ∧
    ((¬ l < m ∧ ¬ r < n ∧ m = n) ∨ (l < m ∧ r < n ∧ sub B m l = sub B n r)))
end

include f in
theorem tintEq (facts : Facts M) (u : l ≤ r) : tint D R p a l k =
    tint D R p a r (R5TRTrack.shift R (pivot R a l) (sub R r l) k) := by
  have tr := transfer facts R (P:=fun B z => Adjust B (B.left (B.left z)) (B.right (B.left z))
    (B.left (B.right z)) (B.right (B.right z))) (by unfold Adjust; dsimp only; track_pr) (by
      intro z
      unfold Adjust owner pivot add sub R5TRTrack.shift
      action_std
      unfold TBMSY.BTBMS.NER.bump
      split <;> omega) (R.pair (R.pair a l) (R.pair r k))
  simp only [R.left_pair,R.right_pair] at tr
  obtain ⟨e,b⟩ := tr (not_lt.mpr u)
  unfold tint
  by_cases h : k < owner R a
  · rw [e h,if_pos h,if_pos h]
  obtain ⟨w,v⟩ := b h
  rw [if_neg h,if_neg w]
  unfold shiftBy field Ground.pack
  simp only [R.less,f.p.pack]
  rcases v with ⟨o,q,j⟩|⟨o,q,j⟩
  · rw [if_neg o,if_neg q,j]
  rw [if_pos o,if_pos q]
  exact congrArg (fun n => embed G (embed G (G.numeral n))) j
end
end R5TRNeighbors
