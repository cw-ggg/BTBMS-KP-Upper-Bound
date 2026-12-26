import R5TRTrackRun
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

open TBMSY.BTBMS.NER (bump)
open TBMSY.BTBMS.NER.Raw (raiseColumn)

theorem pr_displace : Primrec (fun z : (ℕ × ℕ) × ℕ => bump z.1.1 z.1.2 z.2) :=
  pr_bump.comp fst snd

theorem pr_raiseE : Primrec (fun z : (ℕ × ℕ) × Expr => TBMSY.BTBMS.NER.Raw.raise z.1.1 z.1.2 z.2) :=
  pr_raise.comp fst snd

theorem pr_raiseC : Primrec (fun z : (ℕ × ℕ) × Column => raiseColumn z.1.1 z.1.2 z.2) :=
  pr_raiseColumn.comp fst snd

theorem pr_add : Primrec (fun z : ℕ × ℕ => z.1 + z.2) := Primrec.nat_add.comp fst snd
theorem pr_sub : Primrec (fun z : ℕ × ℕ => z.1 - z.2) := Primrec.nat_sub.comp fst snd
theorem pr_mul : Primrec (fun z : ℕ × ℕ => z.1 * z.2) := Primrec.nat_mul.comp fst snd

theorem pr_appendE : Primrec (fun z : List Column × List Column => z.1 ++ z.2) :=
  Primrec.list_append.comp fst snd

theorem pr_appendC : Primrec (fun z : List Entry × List Entry => z.1 ++ z.2) :=
  Primrec.list_append.comp fst snd

theorem pr_high : Primrec (fun z : (ℕ × ℕ) × List Entry =>
    z.2.map fun a => (a.1,TBMSY.BTBMS.NER.Raw.raise z.1.1 z.1.2 a.2)) :=
  Primrec.list_map snd (.mk ((fst.comp snd).pair
    (pr_raise.comp (fst.comp fst) (snd.comp snd))))

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

abbrev add (x y : N) := program pr_add R (R.pair x y)
abbrev sub (x y : N) := program pr_sub R (R.pair x y)
abbrev mul (x y : N) := program pr_mul R (R.pair x y)
abbrev shift (r d x : N) := program pr_displace R (R.pair (R.pair r d) x)
abbrev raiseE (r d x : N) := program pr_raiseE R (R.pair (R.pair r d) x)
abbrev raiseC (r d x : N) := program pr_raiseC R (R.pair (R.pair r d) x)
abbrev high (r d x : N) := program pr_high R (R.pair (R.pair r d) x)
abbrev hole (r d a l x : N) := program pr_replace R (R.pair (R.pair r d) (R.pair a (R.pair l x)))
end

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

def Rebase (r d p c v h : N) : Prop :=
  let e := raiseE R r d
  let a := raiseC R r d
  (v < r → shift R r d v = v) ∧ (¬v < r → shift R r d v = add R v d) ∧
  e R.zero = R.zero ∧ a R.zero = R.zero ∧
  e (sn R p c) = sn R (e p) (a c) ∧
  a (cs R c v h) = cs R (a c) (shift R r d v) (e h)
end

theorem rebase {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    (facts : Facts M) (r d p c v h : M.N) : Rebase R r d p c v h := by
  have tr := transfer facts R (P := fun B z => Rebase B
      (B.left z)
      (B.left (B.right z))
      (B.left (B.right (B.right z)))
      (B.left (B.right (B.right (B.right z))))
      (B.left (B.right (B.right (B.right (B.right z)))))
      (B.right (B.right (B.right (B.right (B.right z))))))
    (by unfold Rebase; track_pr) (by
    intro z
    unfold Rebase
    try dsimp only
    simp only [shift,add,raiseE,raiseC,cs,sn]
    action_std
    refine ⟨fun h => if_pos h,fun h => if_neg h,rfl,rfl,?_,?_⟩ <;>
      simp only [raiseColumn,TBMSY.BTBMS.NER.Raw.raise,col_code,expr_code])
    (R.pair r (R.pair d (R.pair p (R.pair c (R.pair v h)))))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

def HoleStep (r d a l p c v h : N) : Prop :=
  let e := raiseE R r d
  let f := hole R r d a
  f l R.zero = R.zero ∧
  f R.zero (sn R p c) = program pr_ofColumns R (program pr_appendE R
    (R.pair (program pr_columns R (e p)) a)) ∧
  f (R.S l) (sn R p R.zero) = sn R (e p) R.zero ∧
  f (R.S l) (sn R p (cs R c v h)) =
    sn R (e p) (cs R (raiseC R r d c) (shift R r d v) (f l h))
end

theorem holeStep {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    (facts : Facts M) (r d a l p c v h : M.N) : HoleStep R r d a l p c v h := by
  have tr := transfer facts R (P := fun B z => HoleStep B
      (B.left z)
      (B.left (B.right z))
      (B.left (B.right (B.right z)))
      (B.left (B.right (B.right (B.right z))))
      (B.left (B.right (B.right (B.right (B.right z)))))
      (B.left (B.right (B.right (B.right (B.right (B.right z))))))
      (B.left (B.right (B.right (B.right (B.right (B.right (B.right z)))))))
      (B.right (B.right (B.right (B.right (B.right (B.right (B.right z))))))))
    (by unfold HoleStep; track_pr) (by
    intro z
    unfold HoleStep
    try dsimp only
    simp only [raiseE,raiseC,shift,hole,sn,cs]
    action_std
    refine ⟨?_,rfl,rfl,rfl⟩
    rw [TBMSY.BTBMS.NER.Raw.replace]; rfl)
    (R.pair r (R.pair d (R.pair a (R.pair l (R.pair p (R.pair c (R.pair v h)))))))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

def HighSource (r d v h l : N) : Prop :=
  high R r d R.zero = R.zero ∧
  high R r d (sn R (R.pair v h) l) = sn R (R.pair v (raiseE R r d h)) (high R r d l)
end

theorem highSource {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    (facts : Facts M) (r d v h l : M.N) : HighSource R r d v h l := by
  have tr := transfer facts R (P := fun B z => HighSource B
      (B.left z)
      (B.left (B.right z))
      (B.left (B.right (B.right z)))
      (B.left (B.right (B.right (B.right z))))
      (B.right (B.right (B.right (B.right z)))))
    (by unfold HighSource; track_pr) (by
    intro z
    unfold HighSource
    try dsimp only
    simp only [high,raiseE,sn]
    action_std
    simp only [snoc_std,prod_std,ofNat_nat,List.map_cons,encode_list_cons,encode_prod_val,
      encode_nat]
    exact ⟨rfl,trivial⟩)
    (R.pair r (R.pair d (R.pair v (R.pair h l))))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr

end
end R5TRTrack
