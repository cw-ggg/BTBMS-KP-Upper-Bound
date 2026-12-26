import R5TRTrackSource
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

open TBMSY.BTBMS.NER.Raw (raised_columns raised_entries raiseColumn)
open TBMSY.BTBMS.NER (bump)

local notation "up" => TBMSY.BTBMS.NER.Raw.raise

theorem inside_up (r d : ℕ) (x : Expr) (p : Route) :
    inside (up r d x) p = (inside x p).map (up r d) := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p z ih =>
    obtain ⟨j,k⟩ := z
    rw [deep,deep,slot,slot,column,column,ih]
    cases inside x p with
    | none => rfl
    | some b =>
      simp only [Option.map_some,Option.bind_some,raised_columns,List.getElem?_map]
      cases b.columns[j]? with
      | none => rfl
      | some c =>
        simp only [Option.map_some,Option.bind_some,raised_entries,List.getElem?_map]
        cases c.entries[k]? <;> rfl

theorem slot_up (r d : ℕ) (x : Expr) (s : Slot) :
    slot (up r d x) s = (slot x s).map (raised r d) := by
  simp only [slot,column,inside_up,Option.bind_assoc,Option.bind_map,Option.map_bind,Function.comp_def,
    raised_columns,raised_entries,List.getElem?_map]

theorem pr_count : Primrec (fun x : Column => x.entries.length) := Primrec.list_length.comp pr_entries

theorem copies_entries (c : Column) (v : ℕ) (h : Expr) (n : ℕ) :
    (copies c v h n).entries = c.entries ++ List.replicate n (v,h) := by
  induction n with
  | zero => simp [copies,TBMS.Floor.refine]
  | succ n ih => rw [copies_next,Column.entries,ih,List.replicate_succ',List.append_assoc]
theorem guarded {p : Prop} [Decidable p] {x : Option Expr} (e : ¬(if p then none else x) = none) :
    ¬p := fun h => e (if_pos h)


section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

def CopyAt (r d x s v h : N) : Prop :=
  let src := program pr_slot R (R.pair x s)
  let dst := program pr_slot R (R.pair (raiseE R r d x) s)
  (dst = R.zero ↔ src = R.zero) ∧
  (src = R.S (R.pair v h) → dst = R.S (R.pair (shift R r d v) (raiseE R r d h)))
end

theorem copyAt {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    (facts : Facts M) (r d x s v h : M.N) : CopyAt R r d x s v h := by
  have tr := transfer facts R (P := fun B z => CopyAt B
      (B.left z)
      (B.left (B.right z))
      (B.left (B.right (B.right z)))
      (B.left (B.right (B.right (B.right z))))
      (B.left (B.right (B.right (B.right (B.right z)))))
      (B.right (B.right (B.right (B.right (B.right z))))))
    (by unfold CopyAt; track_pr) (by
    intro z
    unfold CopyAt
    try dsimp only
    simp only [raiseE,shift]
    action_std
    simp only [slot_up,Option.map_eq_none_iff,some_iff,prod_std,ofNat_nat,ofNat_encode]
    exact ⟨trivial,fun e => by rw [e]; rfl⟩)
    (R.pair r (R.pair d (R.pair x (R.pair s (R.pair v h)))))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

def SpecialAt (c v h n j : N) : Prop :=
  let len := program pr_count R c
  let row := repeatAt R c v h n
  let dst := program pr_rAt R (R.pair (program pr_entries R row) j)
  program pr_count R row = add R len n ∧
  (j < len → dst = program pr_rAt R (R.pair (program pr_entries R c) j)) ∧
  (¬j < len → j < add R len n → dst = R.S (R.pair v h)) ∧
  (¬j < add R len n → dst = R.zero)
end

theorem specialAt {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    (facts : Facts M) (c v h n j : M.N) : SpecialAt R c v h n j := by
  have tr := transfer facts R (P := fun B z => SpecialAt B
      (B.left z)
      (B.left (B.right z))
      (B.left (B.right (B.right z)))
      (B.left (B.right (B.right (B.right z))))
      (B.right (B.right (B.right (B.right z)))))
    (by unfold SpecialAt; track_pr) (by
    intro z
    unfold SpecialAt
    try dsimp only
    simp only [repeatAt,add]
    action_std
    simp only [copies_entries,List.length_append,List.length_replicate,some_iff,prod_std,ofNat_nat]
    refine ⟨trivial,fun e => ?_,fun a b => ?_,fun e => ?_⟩
    · rw [List.getElem?_append_left e]
    · rw [List.getElem?_append_right (le_of_not_gt a),List.getElem?_replicate,if_pos (by omega)]
    · rw [List.getElem?_eq_none (by simp only [List.length_append,List.length_replicate]; omega)])
    (R.pair c (R.pair v (R.pair h (R.pair n j))))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

def RootSource (k x r t c l n : N) : Prop :=
  let delta := sub R r k
  let idx := sub R delta (R.S R.zero)
  let src := program pr_source R (R.pair x idx)
  ¬joinAt R k x r t c l n = R.zero →
    k < r ∧ r < t ∧ idx < program pr_width R x ∧
    program pr_column R (R.pair x (R.pair R.zero idx)) = R.S src
end

theorem rootSource {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    (facts : Facts M) (k x r t c l n : M.N) : RootSource R k x r t c l n := by
  have tr := transfer facts R (P := fun B z => RootSource B
      (B.left z)
      (B.left (B.right z))
      (B.left (B.right (B.right z)))
      (B.left (B.right (B.right (B.right z))))
      (B.left (B.right (B.right (B.right (B.right z)))))
      (B.left (B.right (B.right (B.right (B.right (B.right z))))))
      (B.right (B.right (B.right (B.right (B.right (B.right z)))))))
    (by unfold RootSource; track_pr) (by
    intro z
    unfold RootSource
    try dsimp only
    simp only [sub,joinAt,fields]
    action_std
    simp only [some_iff,ofNat_encode]
    intro ok
    unfold splice at ok
    dsimp only [focus] at ok
    have e := guarded ok
    refine ⟨by omega,by omega,by omega,?_⟩
    simp only [column,inside,List.foldl_nil,Option.bind_some]
    rw [List.getElem?_eq_getElem (by omega)]; rfl)
    (R.pair k (R.pair x (R.pair r (R.pair t (R.pair c (R.pair l n))))))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr

end
end R5TRTrack
