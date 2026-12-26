import R5TRSplitIssue
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
namespace R5TRSplit
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback
open Primrec (fst snd const)
noncomputable section

def flat (l : List Column) := l.flatMap (fun c => 1 :: (tapes (encode c)).2 ++ [0])

theorem flatten (H : Expr) : (tapes (encode H)).1 = flat H.columns := by
  cases H with
  | nil => exact congrArg Prod.fst tapes_zero
  | snoc H c => rw [forest_snoc,flatten H,Expr.columns]; simp [flat]

def portion (H : Expr) (l r : ℕ) := Expr.ofColumns ((H.columns.take r).drop l)

theorem pr_portion : Primrec (fun z : Expr × ℕ × ℕ => portion z.1 z.2.1 z.2.2) :=
  pr_ofColumns.comp (Primrec.list_drop.comp (fst.comp snd)
    (Primrec.list_take.comp (snd.comp snd) (pr_columns.comp fst)))

theorem pr_pos : Primrec (fun z : Expr × ℕ => (flat (z.1.columns.take z.2)).length) := by
  refine (pr_length.comp (Primrec.encode.comp (pr_ofColumns.comp
    (Primrec.list_take.comp snd (pr_columns.comp fst))))).of_eq ?_
  intro z
  rw [flatten,TBMSY.Band.list_columns]

theorem concat (H : Expr) {l r : ℕ} (h : l ≤ r) :
    flat (H.columns.take r) = flat (H.columns.take l) ++ flat (portion H l r).columns := by
  rw [portion,TBMSY.Band.list_columns]
  have e := List.take_append_drop l (H.columns.take r)
  rw [List.take_take,min_eq_left h] at e
  exact (congrArg flat e.symm).trans (List.flatMap_append ..)

theorem pick (H : Expr) {l r i : ℕ} (h : l ≤ r)
    (u : i < (flat (portion H l r).columns).length) :
    (flat H.columns)[(flat (H.columns.take l)).length+i]? = (flat (portion H l r).columns)[i]? := by
  have e : flat H.columns = flat (H.columns.take r) ++ flat (H.columns.drop r) := by
    exact (congrArg flat (List.take_append_drop r H.columns).symm).trans (List.flatMap_append ..)
  rw [e,concat H h,List.append_assoc,List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left,List.getElem?_append_left u]

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

abbrev part (H l r : N) := program pr_portion R (R.pair H (R.pair l r))
abbrev offset (H l : N) := program pr_pos R (R.pair H l)
abbrev len (H : N) := program pr_length R H
abbrev raw (H i : N) := program pr_token R (R.pair H i)

def Span (H l r i : N) :=
  offset R H R.zero = R.zero ∧ offset R H (width R H) = len R H ∧
  (¬r < l → ¬width R H < r →
    add R l (width R (part R H l r)) = r ∧
    add R (offset R H l) (len R (part R H l r)) = offset R H r ∧
    (i < len R (part R H l r) → raw R H (add R (offset R H l) i) = raw R (part R H l r) i) ∧
    (i < width R (part R H l r) → readCol R H (add R l i) = readCol R (part R H l r) i))
end

variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)

theorem span (facts : Facts M) (H l r i : M.N) : Span R H l r i := by
  have tr := transfer facts R (P:=fun B z => Span B (B.left z) (B.left (B.right z))
    (B.left (B.right (B.right z))) (B.right (B.right (B.right z))))
    (by unfold Span; track_pr) (by
      intro z
      unfold Span offset width len raw add part readCol
      action_std
      generalize U.left z = H
      generalize U.left (U.right z) = l
      generalize U.left (U.right (U.right z)) = r
      generalize U.right (U.right (U.right z)) = i
      rw [← encode_ofNat (α:=Expr) H]
      simp only [ofNat_encode,flatten,List.take_length]
      refine ⟨rfl,trivial,fun h e => ?_⟩
      have m := not_lt.mp h
      have n := not_lt.mp e
      refine ⟨?_,?_,fun p => by rw [pick _ m p],?_⟩
      · simp only [portion,TBMSY.Band.list_columns,List.length_drop,List.length_take,min_eq_left n]
        exact Nat.add_sub_of_le m
      · rw [concat _ m,List.length_append]
      simp only [portion,TBMSY.Band.list_columns,List.length_drop,List.length_take,min_eq_left n]
      intro lt
      rw [List.getElem?_drop,List.getElem?_take_of_lt (show l+i < r by omega)])
    (R.pair H (R.pair l (R.pair r i)))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr

open GapStudy.ThreeSort.Local R5TRClock R5TRAlignment.Frame
variable {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G} {D : Frozen G} {R}
  (f : Frame path R) {H l r i : M.N} {x y p : M.R} {a : M.N}

include f in
theorem exactLetter (facts : Facts M) (h : l ≤ r) (e : r ≤ width R H)
    (u : D.Whole R p a H x) (v : D.Whole R p a (part R H l r) y)
    (t : i < len R (part R H l r)) : G.col x (add R (offset R H l) i) = G.col y i := by
  have eq := ((span R facts H l r i).2.2 (not_lt.mpr h) (not_lt.mpr e)).2.2.1 t
  rw [u,v]
  unfold Frozen.letter Ground.pack
  dsimp only
  rw [f.p.pack]
  unfold raw at eq
  rw [eq]
end
end R5TRSplit
