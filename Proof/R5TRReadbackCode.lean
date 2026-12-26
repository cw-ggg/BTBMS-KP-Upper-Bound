import R5TRReadbackRange

/-! A full height traversal. A forest emits one opening 1 and one closing
0 per column. A row emits parent k as k+2, then the height and a closing 0.
Thus an empty column is visible, including at the end of a forest. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5TRReadback
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment
open R5WCode Encodable Denumerable TBMS.Native
open Primrec (fst snd const)
noncomputable section

abbrev Tape := List ℕ × List ℕ

def mix (u v w : Tape) (k : ℕ) : Tape :=
  (u.1 ++ 1 :: v.2 ++ [0],u.2 ++ (k+2) :: w.1 ++ [0])

def tapes (n : ℕ) : Tape := Nat.strongRecOn n (fun i f => match i with
  | 0 => ([],[])
  | j+1 => mix (f _ (Nat.lt_succ_of_le (Nat.unpair_left_le j)))
      (f _ (Nat.lt_succ_of_le (Nat.unpair_right_le j)))
      (f _ (Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.unpair_right_le j))))
      j.unpair.2.unpair.1)

theorem tapes_zero : tapes 0 = ([],[]) := by rw [tapes,Nat.strongRecOn_eq]

theorem tapes_step (j : ℕ) : tapes (j+1) = mix (tapes j.unpair.1) (tapes j.unpair.2)
    (tapes j.unpair.2.unpair.2) j.unpair.2.unpair.1 := by
  conv_lhs => rw [tapes,Nat.strongRecOn_eq]
  rfl

theorem forest_snoc (p : Expr) (c : Column) : (tapes (encode (p.snoc c))).1 =
    (tapes (encode p)).1 ++ 1 :: (tapes (encode c)).2 ++ [0] := by
  rw [expr_code,tapes_step,Nat.unpair_pair]; rfl

theorem row_snoc (c : Column) (k : ℕ) (h : Expr) : (tapes (encode (c.snoc k h))).2 =
    (tapes (encode c)).2 ++ (k+2) :: (tapes (encode h)).1 ++ [0] := by
  rw [col_code,tapes_step,Nat.unpair_pair,Nat.unpair_pair]; rfl

def stage (p : Unit × ℕ) (t : List Tape) := if p.2 = 0 then ([],[]) else
  let j := (p.2-1).unpair
  mix (t.getD j.1 default) (t.getD j.2 default) (t.getD j.2.unpair.2 default) j.2.unpair.1

theorem pr_tapes : Primrec tapes := by
  have h : Primrec₂ (fun (_ : Unit) (i : ℕ) => tapes i) := by
    apply pr_table _ stage
    · have n := snd.comp (fst (α:=Unit × ℕ) (β:=List Tape))
      have j := Primrec.unpair.comp (Primrec.nat_sub.comp n (const 1))
      have k := Primrec.unpair.comp (snd.comp j)
      have u := (Primrec.list_getD (default : Tape)).comp snd (fst.comp j)
      have v := (Primrec.list_getD (default : Tape)).comp snd (snd.comp j)
      have w := (Primrec.list_getD (default : Tape)).comp snd (snd.comp k)
      have append := Primrec.list_append (α:=ℕ)
      have first := append.comp (fst.comp u) (Primrec.list_cons.comp (const 1) (snd.comp v))
      have second := append.comp (snd.comp u) (Primrec.list_cons.comp
        (Primrec.nat_add.comp (fst.comp k) (const 2)) (fst.comp w))
      exact .mk (Primrec.ite (Primrec.eq.comp n (const 0)) (const ([],[]))
        ((append.comp first (const [0])).pair (append.comp second (const [0]))))
    intro _ i t ih
    change ∀ j, j < i → t.getD j default = tapes j at ih
    cases i with
    | zero => exact tapes_zero.symm
    | succ j =>
      simp only [stage,Nat.succ_ne_zero,if_false,Nat.add_one_sub_one,tapes_step,
        ih _ (Nat.lt_succ_of_le (Nat.unpair_left_le j)),
        ih _ (Nat.lt_succ_of_le (Nat.unpair_right_le j)),
        ih _ (Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.unpair_right_le j)))]
  exact h.comp (const ()) Primrec.id

theorem pr_token : Primrec (fun z : ℕ × ℕ => ((tapes z.1).1[z.2]?).getD 0) :=
  Primrec.option_getD.comp (Primrec.list_getElem?.comp (fst.comp (pr_tapes.comp fst)) snd) (const 0)

theorem pr_width : Primrec (fun z : Expr × R5TRTrack.Addr =>
    ((column z.1 z.2).getD Column.nil).entries.length) :=
  Primrec.list_length.comp (pr_entries.comp (Primrec.option_getD.comp pr_column (const Column.nil)))

variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)

theorem bound (facts : Facts M) {x a j k H : M.N} (e : cell R x a j k H) :
    M.pred lessIndex j (program pr_width R (R.pair x a)) := by
  have u := Raw.PR.id.left
  have l := u.right.right
  have law := (((program_pr pr_slot).comp u).eq Raw.PR.id.right.succ).imp
    (l.lt ((program_pr pr_width).comp (u.left.pair u.right.left)))
  have t := transfer facts R law (by
    intro z
    have r (i) : ofNat (Expr × R5TRTrack.Addr × ℕ) i =
        (ofNat Expr (U.left i),ofNat R5TRTrack.Addr (U.left (U.right i)),U.right (U.right i)) := by
      conv_lhs => rw [←U.pair_unpair i,pair_std,prod_std]
      rw [←U.pair_unpair (U.right i),pair_std,prod_std,ofNat_nat]
      rw [lPair,rPair]
    track_std
    simp only [r,some_iff,slot,encode_nat]
    intro h
    obtain ⟨c,b,y⟩ := Option.bind_eq_some_iff.mp h
    rw [b,Option.getD_some]
    exact List.getElem?_eq_some_iff.mp y |>.choose) (R.pair (R.pair x (R.pair a j)) (R.pair k H))
  simp only [R.left_pair,R.right_pair] at t
  rw [R.less]
  exact t e

theorem pr_length : Primrec (fun z : ℕ => (tapes z).1.length) :=
  Primrec.list_length.comp (fst.comp pr_tapes)

theorem padding (facts : Facts M) {H i : M.N}
    (h : ¬ M.pred lessIndex i (program pr_length R H)) :
    program pr_token R (R.pair H i) = R.zero := by
  have k := Raw.PR.id.left
  have j := Raw.PR.id.right
  have law := (j.lt ((program_pr pr_length).comp k)).neg.imp
    (((program_pr pr_token).comp (k.pair j)).eq Raw.PR.zero)
  have t := transfer facts R law (by
    intro z
    track_std
    simp only [encode_nat,not_lt]
    intro b
    rw [List.getElem?_eq_none b]; rfl) (R.pair H i)
  simp only [R.left_pair,R.right_pair] at t
  rw [R.less] at h
  exact t h

theorem pr_forest : Primrec (fun i : ℕ => (tapes i).1) := fst.comp pr_tapes
theorem pr_row : Primrec (fun i : ℕ => (tapes i).2) := snd.comp pr_tapes

theorem pr_join : Primrec (fun z : List ℕ × ℕ × List ℕ => z.1 ++ z.2.1 :: z.2.2 ++ [0]) :=
  Primrec.list_append.comp (Primrec.list_append.comp fst (Primrec.list_cons.comp
    (fst.comp snd) (snd.comp snd))) (const [0])

theorem forestLaw (facts : Facts M) (x c : M.N) :
    program pr_forest R (sn R x c) = program pr_join R (R.pair (program pr_forest R x)
      (R.pair (R.S R.zero) (program pr_row R c))) := by
  have e := Raw.PR.id.left
  have v := Raw.PR.id.right
  have law := ((program_pr pr_forest).comp (e.pair v).succ).eq
    ((program_pr pr_join).comp (((program_pr pr_forest).comp e).pair
      (Raw.PR.zero.succ.pair ((program_pr pr_row).comp v))))
  have t := transfer facts R law (by
    intro z
    track_std
    rw [tapes_step,Nat.unpair_pair]; rfl) (R.pair x c)
  simp only [R.left_pair,R.right_pair] at t
  exact t

theorem rowLaw (facts : Facts M) (c k H : M.N) :
    program pr_row R (cs R c k H) = program pr_join R (R.pair (program pr_row R c)
      (R.pair (R.S (R.S k)) (program pr_forest R H))) := by
  have u := Raw.PR.id.left
  have v := Raw.PR.id.right.left
  have w := Raw.PR.id.right.right
  have law := ((program_pr pr_row).comp (u.pair (v.pair w)).succ).eq
    ((program_pr pr_join).comp (((program_pr pr_row).comp u).pair
      (v.succ.succ.pair ((program_pr pr_forest).comp w))))
  have t := transfer facts R law (by
    intro z
    track_std
    rw [tapes_step,Nat.unpair_pair,Nat.unpair_pair]; rfl) (R.pair c (R.pair k H))
  simp only [R.left_pair,R.right_pair] at t
  exact t
end
end R5TRReadback
