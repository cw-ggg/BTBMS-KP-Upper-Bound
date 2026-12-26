import R5TRTrackRecord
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

theorem ofNat_cons {α : Type} [Denumerable α] (a b : ℕ) :
    ofNat (List α) (Nat.pair a b).succ = ofNat α a :: ofNat (List α) b := by
  rw [←ofNat_encode (ofNat α a :: ofNat (List α) b)]
  rw [encode_list_cons,encode_ofNat,encode_ofNat]


theorem pr_atColumn : Primrec (fun z : Expr × ℕ => z.1.columns[z.2]?) :=
  Primrec.list_getElem?.comp (pr_columns.comp fst) snd

theorem pr_push : Primrec (fun z : Route × ℕ × ℕ => z.1 ++ [z.2]) :=
  Primrec.list_concat.comp fst snd

theorem deep (x : Expr) (p : Route) (j k : ℕ) :
    inside x (p ++ [(j,k)]) = (slot x ((p,j),k)).map Prod.snd := by
  simp [inside,slot,column,lookup,List.foldl_append,Option.bind_assoc]

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

def Trunk (p c k v h : N) : Prop :=
  program pr_trunc R (sn R p c) = p ∧
  program pr_width R R.zero = R.zero ∧
  program pr_width R (sn R p c) = R.S (program pr_width R p) ∧
  pos R k p = R.S (add R k (program pr_width R p)) ∧
  program pr_columns R (sn R p c) = program pr_appendE R
    (R.pair (program pr_columns R p) (sn R c R.zero)) ∧
  program pr_entries R (cs R c v h) = program pr_appendC R
    (R.pair (program pr_entries R c) (sn R (R.pair v h) R.zero))
end

theorem trunk {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    (facts : Facts M) (p c k v h : M.N) : Trunk R p c k v h := by
  have tr := transfer facts R (P := fun B z => Trunk B
      (B.left z)
      (B.left (B.right z))
      (B.left (B.right (B.right z)))
      (B.left (B.right (B.right (B.right z))))
      (B.right (B.right (B.right (B.right z)))))
    (by unfold Trunk; track_pr) (by
    intro z
    unfold Trunk
    try dsimp only
    simp only [sn,cs,pos,add]
    action_std
    simp only [TBMSY.BTBMS.NER.Raw.dropLast,encode_ofNat,Expr.columns,List.length_append,
      List.length_cons,List.length_nil,Column.entries,ofNat_cons,prod_std,ofNat_nat,list_zero]
    trivial)
    (R.pair p (R.pair c (R.pair k (R.pair v h))))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

def Slice (x j k c : N) : Prop :=
  let a := program pr_after R (R.pair x j)
  let read := fun b i => program pr_atColumn R (R.pair b i)
  read a k = read x (add R j k) ∧
  read x j = program pr_column R (R.pair x (R.pair R.zero j)) ∧
  (read x j = R.S c → program pr_source R (R.pair x j) = c) ∧
  (read x j = R.zero → program pr_source R (R.pair x j) = R.zero)
end

theorem slice {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    (facts : Facts M) (x j k c : M.N) : Slice R x j k c := by
  have tr := transfer facts R (P := fun B z => Slice B
      (B.left z)
      (B.left (B.right z))
      (B.left (B.right (B.right z)))
      (B.right (B.right (B.right z))))
    (by unfold Slice; track_pr) (by
    intro z
    unfold Slice
    try dsimp only
    simp only [add]
    action_std
    simp only [TBMSY.Band.list_columns,List.getElem?_drop,some_iff]
    refine ⟨trivial,rfl,fun h => ?_,fun h => ?_⟩
    · rw [h,Option.getD_some,encode_ofNat]
    · rw [h]; rfl)
    (R.pair x (R.pair j (R.pair k c)))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

def Descendant (x p j k i v h : N) : Prop :=
  let s := R.pair (R.pair p j) k
  let inner := R.pair (program pr_push R (R.pair p (R.pair j k))) i
  (program pr_slot R (R.pair x s) = R.S (R.pair v h) →
    program pr_column R (R.pair x inner) = program pr_atColumn R (R.pair h i)) ∧
  (program pr_slot R (R.pair x s) = R.zero →
    program pr_column R (R.pair x inner) = R.zero)
end

theorem descendant {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    (facts : Facts M) (x p j k i v h : M.N) : Descendant R x p j k i v h := by
  have tr := transfer facts R (P := fun B z => Descendant B
      (B.left z)
      (B.left (B.right z))
      (B.left (B.right (B.right z)))
      (B.left (B.right (B.right (B.right z))))
      (B.left (B.right (B.right (B.right (B.right z)))))
      (B.left (B.right (B.right (B.right (B.right (B.right z))))))
      (B.right (B.right (B.right (B.right (B.right (B.right z)))))))
    (by unfold Descendant; track_pr) (by
    intro z
    unfold Descendant
    try dsimp only
    action_std
    simp only [some_iff,prod_std,ofNat_nat,column,deep]
    exact ⟨fun e => by rw [e]; rfl,fun e => by rw [e]; rfl⟩)
    (R.pair x (R.pair p (R.pair j (R.pair k (R.pair i (R.pair v h))))))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr

end
end R5TRTrack
