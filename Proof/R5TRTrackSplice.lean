import R5TRTrackPhase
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


theorem pr_width : Primrec (fun x : Expr => x.columns.length) := Primrec.list_length.comp pr_columns

theorem pr_source : Primrec (fun z : Expr × ℕ => z.1.columns[z.2]?.getD .nil) :=
  Primrec.option_getD.comp (Primrec.list_getElem?.comp (pr_columns.comp fst) snd) (const Column.nil)

theorem pr_after : Primrec (fun z : Expr × ℕ => Expr.ofColumns (z.1.columns.drop z.2)) :=
  pr_ofColumns.comp (Primrec.list_drop.comp snd (pr_columns.comp fst))

theorem encE_zero (x : Expr) : encode x = 0 ↔ x = .nil :=
  encode_injective.eq_iff (a := x) (b := Expr.nil)

theorem encL_zero {α : Type} [Encodable α] (x : List α) : encode x = 0 ↔ x = [] :=
  encode_injective.eq_iff (a := x) (b := [])

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

def SpliceLaw (k x r t c l n : N) : Prop :=
  let delta := sub R r k
  let root := program pr_source R (R.pair x (sub R delta (R.S R.zero)))
  let after := program pr_after R (R.pair x delta)
  let s := cursor R r (sub R t r) (program pr_entries R root) (program pr_entries R c)
  let bad := (¬k < r ∨ add R k (program pr_width R x) < r ∨ ¬r < t) ∨
    (R.zero < n ∧ after = R.zero ∧ s = R.zero)
  let out := joinAt R k x r t c l n
  let fresh := phase R r t c l after s R.zero n
  (bad → out = R.zero) ∧ (¬bad → out = R.S (hole R R.zero R.zero fresh l x))
end

theorem spliceLaw {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    (facts : Facts M) (k x r t c l n : M.N) : SpliceLaw R k x r t c l n := by
  have tr := transfer facts R (P := fun B z => SpliceLaw B
      (B.left z)
      (B.left (B.right z))
      (B.left (B.right (B.right z)))
      (B.left (B.right (B.right (B.right z))))
      (B.left (B.right (B.right (B.right (B.right z)))))
      (B.left (B.right (B.right (B.right (B.right (B.right z))))))
      (B.right (B.right (B.right (B.right (B.right (B.right z)))))))
    (by unfold SpliceLaw; track_pr) (by
    intro z
    unfold SpliceLaw
    try dsimp only
    simp only [sub,add,cursor,joinAt,fields,phase,hole]
    action_std
    simp only [encE_zero,encL_zero,not_lt,focus,splice]
    constructor
    · rintro (h|h)
      · simp only [h,if_true]
      · simp only [h,and_self,if_true,ite_self]
    · intro h
      simp only [not_or.mp h |>.1,not_or.mp h |>.2,if_false]
      rfl)
    (R.pair k (R.pair x (R.pair r (R.pair t (R.pair c (R.pair l n))))))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

def Comparisons (x y : N) : Prop :=
  let d := program pr_cmpPair R (R.pair x y)
  d = num R.toRaw (encode Ordering.lt) ∨ d = num R.toRaw (encode Ordering.eq) ∨
    d = num R.toRaw (encode Ordering.gt)
end

theorem comparisons {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    (facts : Facts M) (x y : M.N) : Comparisons R x y := by
  have tr := transfer facts R (P := fun B z => Comparisons B
      (B.left z)
      (B.right z))
    (by unfold Comparisons; track_pr) (by
    intro z
    unfold Comparisons
    try dsimp only
    action_std
    cases TBMS.Native.cmp _ _ <;> simp)
    (R.pair x y)
  simp only [R.left_pair,R.right_pair] at tr
  exact tr

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

def Flag (k b r t c l s : N) : Prop :=
  mark R k b = sn R r (R.pair t (R.pair c (R.pair l s))) →
    s = num R.toRaw (encode false) ∨ s = num R.toRaw (encode true)
end

theorem flag {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    (facts : Facts M) (k b r t c l s : M.N) : Flag R k b r t c l s := by
  have tr := transfer facts R (P := fun B z => Flag B
      (B.left z)
      (B.left (B.right z))
      (B.left (B.right (B.right z)))
      (B.left (B.right (B.right (B.right z))))
      (B.left (B.right (B.right (B.right (B.right z)))))
      (B.left (B.right (B.right (B.right (B.right (B.right z))))))
      (B.right (B.right (B.right (B.right (B.right (B.right z)))))))
    (by unfold Flag; track_pr) (by
    intro z
    unfold Flag
    try dsimp only
    simp only [mark,sn]
    action_std
    cases locate _ _ with
    | none => simp
    | some f =>
      obtain ⟨a,b,c,d,u⟩ := f
      simp only [encode_some,Nat.succ.injEq,mark_code,Nat.pair_eq_pair]
      rintro ⟨_,_,_,_,h⟩
      rw [←h]; cases u <;> simp)
    (R.pair k (R.pair b (R.pair r (R.pair t (R.pair c (R.pair l s))))))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr

end
end R5TRTrack
