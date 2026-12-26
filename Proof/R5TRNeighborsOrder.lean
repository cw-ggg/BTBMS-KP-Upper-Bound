import R5TRNeighborsDiff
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

def label (D : Frozen G) (R : RawModel M.pred) (p : M.R) (a k : M.N) :=
  if k < owner R a then G.pair (G.numeral G.zero) (G.col (D.data p) k)
  else embed G (G.numeral (field R k a))

abbrev labelAxis (D : Frozen G) := R5TRClock.sum G D.names (numbers G)

omit [LinearOrder M.N] [Zero M.N] in
theorem raiseLt {A B : Axis M} (a : A.has x) (b : A.has y) (v : A.lt x y) :
    (R5TRClock.sum G B A).lt (embed G x) (embed G y) :=
  .inr ⟨⟨_,a,rfl⟩,⟨_,b,rfl⟩,_,_,v,rfl,rfl⟩

theorem labelMem (D : Frozen G) (R : RawModel M.pred) (p : M.R) (a k : M.N) :
    (labelAxis D).has (label D R p a k) := by
  unfold label
  split
  · exact .inl ⟨_,D.support _ _ (D.single p).choose_spec.1 _,rfl⟩
  exact .inr ⟨_,⟨_,rfl⟩,rfl⟩

theorem labelLt (facts : Facts M) (l : k < b)
    (ord : b < owner R a → D.names.lt (G.col (D.data p) k) (G.col (D.data p) b)) :
    (labelAxis D).lt (label D R p a k) (label D R p a b) := by
  unfold label
  have m := D.support _ _ (D.single p).choose_spec.1 k
  by_cases h : b < owner R a
  · rw [if_pos h,if_pos (l.trans h)]
    exact .inl ⟨⟨_,m,rfl⟩,.inr ⟨_,_,ord h,rfl,rfl⟩⟩
  rw [if_neg h]
  split
  · exact .inl ⟨⟨_,m,rfl⟩,.inl ⟨_,⟨_,rfl⟩,rfl⟩⟩
  rename_i p'
  refine raiseLt ⟨_,rfl⟩ ⟨_,rfl⟩ ⟨_,_,rfl,rfl,?_⟩
  rw [R.less]
  have tr := transfer facts R (P:=fun B z =>
    let u := B.left z
    let x := B.left (B.right z)
    let y := B.right (B.right z)
    ¬x < u → x < y → sub B x u < sub B y u) (by dsimp only; track_pr)
    (by intro z; unfold sub; action_std; omega) (R.pair (owner R a) (R.pair k b))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr p' l

include f in
theorem exactRead (facts : Facts M) (h : D.Whole R p a H x) :
    (raw R H i = R.S R.zero → G.col x i = embed G (stop G)) ∧
    ∀ k, raw R H i = R.S (R.S k) → G.col x i = embed G (embed G (label D R p a k)) := by
  have diff (n) : program Frozen.pr_diff R (R.pair (R.S (R.S n)) (R.S (R.S R.zero))) = n :=
    transfer facts R (P:=fun B z => program Frozen.pr_diff B
      (B.pair (B.S (B.S z)) (B.S (B.S B.zero))) = z) (by track_pr) (by intro z; action_std; omega) n
  have ne (n) : R.S n ≠ R.zero := by
    rw [R.z,R.s]; exact ((R.M.zero _).trans_lt (R.M.lt_next _)).ne'
  rw [h]
  unfold Frozen.letter Ground.one Ground.pack Ground.succ Ground.zero raw label owner
  dsimp only
  rw [f.p.pack,f.p.succ,f.p.zero]
  constructor
  · intro t; rw [t,if_neg (ne _),if_pos rfl]
  intro n t
  rw [t,if_neg (ne _),if_neg (fun p => ne _ (R.succ_injective p)),diff,R.less]
  split
  · rw [Ground.zero,f.p.zero]
  rfl

def OldOrder (D : Frozen G) (R : RawModel M.pred) (p : M.R) (a H J : M.N) :=
  ∀ i k b, raw R H i = R.S (R.S k) → raw R J i = R.S (R.S b) → k < b → b < owner R a →
    D.names.lt (G.col (D.data p) k) (G.col (D.data p) b)

include f in
theorem rawStrict (facts : Facts M) (h : D.Whole R p a H x) (g : D.Whole R p a J y)
    (ord : OldOrder D R p a H J) (l : raw R H i < raw R J i) :
    D.alphabet.lt (G.col x i) (G.col y i) := by
  have cut {k b : M.N} (e : R.S k < R.S b) : k < b := by
    rw [R.s] at e; exact (R.M.next _ _).mp (R.M.lt_next_iff.mp e)
  have min (k : M.N) : ¬k < R.zero := by rw [R.z]; exact not_lt.mpr (R.M.zero _)
  rcases view R (raw R J i) with j|⟨b,j⟩
  · exact (min _ (l.trans_eq j)).elim
  rw [j] at l
  rcases view R (raw R H i) with u|⟨k,u⟩
  · rw [(closedAt f h).mpr u]
    refine .inl ⟨⟨_,rfl,rfl⟩,.inl ?_⟩
    rcases view R b with rfl|⟨c,rfl⟩
    · exact ⟨_,.inl ⟨_,rfl,rfl⟩,((exactRead f facts g).1 j).symm⟩
    exact ⟨_,.inr ⟨_,labelMem ..,rfl⟩,((exactRead f facts g).2 _ j).symm⟩
  rw [u] at l
  have kl := cut l
  rcases view R b with rfl|⟨c,rfl⟩
  · exact (min _ kl).elim
  rw [(exactRead f facts g).2 _ j]
  rcases view R k with rfl|⟨v,rfl⟩
  · rw [(exactRead f facts h).1 u]
    exact raiseLt (.inl ⟨_,rfl,rfl⟩) (.inr ⟨_,labelMem ..,rfl⟩)
      (.inl ⟨⟨_,rfl,rfl⟩,.inl ⟨_,labelMem ..,rfl⟩⟩)
  rw [(exactRead f facts h).2 _ u]
  exact raiseLt (.inr ⟨_,labelMem ..,rfl⟩) (.inr ⟨_,labelMem ..,rfl⟩)
    (raiseLt (labelMem ..) (labelMem ..) (labelLt facts (cut kl) (ord _ _ _ u j (cut kl))))
end
end R5TRNeighbors
