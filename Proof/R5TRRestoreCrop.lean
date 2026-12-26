import R5TRRestoreMatch
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 3000
namespace R5TRRestore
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

open R5TRNeighbors
open R5TRPropagate (event limit Table)
variable {f} {tok u v γ α β : M.R}

theorem colEq (c : Column) : Column.ofEntries c.entries = c := by
  match c with
  | .nil => rfl
  | .snoc c n e =>
    have ih := colEq c
    rw [Column.entries]
    unfold Column.ofEntries at *
    rw [List.foldl_append,ih]; rfl

open R5TRLastWord (cutRoot spliceRoot)

theorem wholeRoot (facts : Facts M) (h : i < count R a H) :
    piece R a H i = cutRoot R (body R a H i) R.zero
      (part R H (R.S (root R a H i)) (root R a H (R.S i))) := by
  have g := transfer facts R (P:=fun B z =>
    let H := B.left z
    let l := B.left (B.right z)
    let r := B.right (B.right z)
    l < r → ¬width B H < r → part B H l r =
      cutRoot B (readCol B H l) B.zero (part B H (B.S l) r)) (by dsimp only; track_pr) (by
      intro z
      unfold width part cutRoot readCol
      action_std
      intro p q
      rw [encode_injective.eq_iff,spliceRoot,portion,portion,TBMSY.Band.list_columns,
        List.drop_eq_getElem_cons (by rw [List.length_take]; omega),List.getElem_take,List.getElem?_eq_getElem (p.trans_le (not_lt.mp q)),
        Option.getD_some,List.drop_zero]
      rw [colEq]) (R.pair H (R.pair (root R a H i) (root R a H (R.S i))))
  simp only [R.left_pair,R.right_pair] at g
  exact g (((laws R facts _ _ _ (R.S i)).1 h).2.2 (by rw [R.s]; exact R.M.lt_next _))
    (not_lt.mpr (bounds facts h).2)

def index (R : RawModel M.pred) (bare : Prop) (t : M.N) : M.N := by
  classical
  exact if bare then R.S (R.S (R.S t)) else R.S t

theorem crop (facts : Facts M) (src : f.At s a j k H) (h : i < count R a H) (t : M.N) :
    raw R (piece R a H i) (index R (top R (body R a H i) = R.zero) t) =
      raw R (cropped R a H i) (R.S t) := by
  obtain ⟨_,_,d,_⟩ := rootAt facts src h
  let c := body R a H i
  let B := part R H (R.S (root R a H i)) (root R a H (R.S i))
  rw [wholeRoot facts h]
  change raw R (cutRoot R c R.zero B) (index R (top R c = R.zero) t) =
    raw R (cutRoot R c (program pr_skip R c) B) (R.S t)
  unfold index
  split
  · rename_i e
    rw [d.2.2.1 e]
    exact ((R5TRLastWord.frontAt R facts c R.zero B _ _ t d.1).2.1 e).2
  rename_i e; rw [(d.2.1 e).1]

include f in
theorem highOffset (facts : Facts M) (e : ¬k < owner R (child R a j l)) :
    ¬k < owner R a ∧ shiftBy G R l (field R k a) =
      embed G (G.numeral (G.succ (field R k (child R a j l)))) := by
  have h := transfer facts R (P:=fun B z =>
    let a := B.left (B.left z)
    let j := B.right (B.left z)
    let l := B.left (B.right z)
    let k := B.right (B.right z)
    let b := child B a j l
    let m := program Frozen.pr_diff B (B.pair k (owner B a))
    ¬k < owner B b → ¬k < owner B a ∧ l < m ∧ sub B m l =
      B.S (program Frozen.pr_diff B (B.pair k (owner B b)))) (by dsimp only; track_pr) (by
      intro z
      unfold child owner sub
      action_std
      have eq (a : R5TRTrack.Addr) (j l) : number (heightPath (a,j),l) = number a + 1 + l :=
        BTBMS.Closure.num_heightPath ⟨address a,j⟩ l
      rw [eq]; omega) (R.pair (R.pair a j) (R.pair l k))
  simp only [R.left_pair,R.right_pair] at h
  obtain ⟨u,v,w⟩ := h e
  refine ⟨u,?_⟩
  unfold shiftBy Ground.pack Ground.succ
  rw [R.less,if_pos v,f.p.pack,f.p.succ]
  exact congrArg (fun n => embed G (G.numeral n)) w

include f in
theorem zeroOffset (facts : Facts M) : shiftBy G R l (field R (owner R a) a) = stop G := by
  have e : field R (owner R a) a = R.zero :=
    transfer facts R (P:=fun B z => program Frozen.pr_diff B (B.pair z z) = B.zero)
      (by track_pr) (by intro z; action_std; omega) _
  rw [e,←f.p.zero,shiftBy,if_neg (G.ar.zero _)]
  rfl
end
end R5TRRestore
