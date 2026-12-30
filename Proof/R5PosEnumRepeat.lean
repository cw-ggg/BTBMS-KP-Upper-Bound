import R5PosEnumLater
set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 10000000
noncomputable section
namespace R5Pos.EnumGraph
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO
open OrdinalBridge.TbmsLower.Beyond (seat Brick Bounded Starts Valid row seat_join seat_name
  slide_seat bound_next block_fp repeat_op mass_reach op_le)
open scoped Ordinal
open R5Pos.Enum (Base)
variable {V X Y : Diagram} {m : List Diagram} {a θ : Ordinal.{0}} {F : Base} {b : Brick}

open R5Pos.Enum (later laterD)
open R5Pos.Graph (total)
open R5TRExtraComplete (globalWO)

noncomputable def layers (b : Brick) : ℕ → Brick
  | 0 => b
  | n+1 => upgrade (layers b n)

def tilePair (b : Brick) (V : Diagram) := pair (V.length+1) (V.length+(b.part V).length)
def repeatPair (b : Brick) (V : Diagram) := latch (V ++ b.part V) (tilePair b V)
def repeatGraph (b : Brick) (V : Diagram) (n : ℕ) := V ++ (layers b n).part V

theorem repeat_series (b : Brick) (V : Diagram) (n : ℕ) :
    series (V ++ b.part V) (tilePair b V) n = repeatGraph b V n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have l := congrArg List.length ih
    rw [series_len,repeatGraph,List.length_append,tilePair,List.length_append] at l
    have k := List.length_pos_iff.mpr (b.nz V)
    rw [series,ih,tile,tilePair,List.length_append,slide_pair (by omega) (by omega),slide,if_pos (by omega),
      repeatGraph,repeatGraph,layers]
    change _ = V ++ ((layers b n).part V ++ pair _ _)
    rw [List.append_assoc]
    congr 3

variable {f : ℕ → Base}

theorem layer_match (ok : Match b (f 0)) (st : ∀ j, f (j+1) = (f j).next) (n : ℕ) :
    Match (layers b n) (f n) := by
  induction n with
  | zero => exact ok
  | succ n ih => rw [layers,st];exact ih.up

theorem repeated (p : Path D (repeatPair b V)) (n : ℕ) : Path D (repeatGraph b V (n+2)) := by
  rw [←repeat_series,←full_latch p]
  exact p.next _ ((sound030.ofPath p).always _)

theorem repeated_rank (ok : Match b (f 0)) (st : ∀ j, f (j+1) = (f j).next)
    (v : 0 < V.length) {n : ℕ} (p : Path D (repeatGraph b V (n+1))) :
    R (repeatGraph b V (n+1)) = price (f n) (R V) := by
  rw [repeatGraph,layers,upgrade_eq] at p ⊢
  exact top_rank (layer_match ok st n) v p

theorem repeated_sup (p : Path D (repeatPair b V)) : R (repeatPair b V) = ⨆ n : ℕ, R (repeatGraph b V (n+2)) := by
  rw [repeatPair,limit_latch p]
  exact iSup_congr fun n => congrArg IBLP.Shift.R (repeat_series b V (n+2))

theorem repeated_rising (p : Path D (repeatPair b V)) : StrictMono (fun n : ℕ => R (repeatGraph b V (n+2))) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have t := repeated p (n+1)
  rw [repeatGraph,layers,upgrade_eq] at t
  rw [show repeatGraph b V (n+2+1) = top (layers b (n+2)) V from upgrade_eq _ _]
  apply proper_lt (sound030.ofPath t)
  · exact (List.prefix_append ..).trans (List.prefix_append ..)
  intro h
  have u := congrArg List.length h
  simp [repeatGraph,top,trunk,floor,block,row] at u

theorem repeat_rank (ok : Match b (f 0)) (st : ∀ j, f (j+1) = (f j).next) (v : 0 < V.length) (p : Path D (repeatPair b V)) :
    R (repeatPair b V) = nfpFamily (fun j => (f j).diagonal) (Order.succ (R V)) := by
  refine le_antisymm ?_ ?_
  · rw [repeated_sup p]
    apply Ordinal.iSup_le
    intro n
    rw [repeated_rank ok st v (repeated p n)]
    exact nfp_le_fp (f (n+1)).continuous.monotone (le_nfpFamily _ _)
      (nfpFamily_fp (f:=(fun j => (f j).diagonal)) (i:=n+1) (f (n+1)).continuous _).le
  apply nfpFamily_le_fp (fun i => (f i).continuous.monotone)
  · rw [repeated_sup p]
    exact (Order.succ_le_iff.mpr ((above _ _).trans_eq (repeated_rank ok st v (repeated p 0)).symm)).trans (Ordinal.le_iSup _ 0)
  intro i
  rw [repeated_sup p,(f i).continuous.map_iSup bddAbove_of_small]
  apply Ordinal.iSup_le
  intro n
  have u := (repeated_rising p).monotone (show n ≤ n+i by omega)
  have fp : (f (n+i+1)).diagonal (R (repeatGraph b V (n+i+2))) = R (repeatGraph b V (n+i+2)) := by
    rw [repeated_rank ok st v (repeated p (n+i))];exact nfp_fp (f (n+i+1)).continuous _
  exact (((f i).continuous.monotone u).trans_eq (Enum.inherit_seq f st (by omega) fp)).trans (Ordinal.le_iSup _ (n+i))

#print axioms repeat_rank
end R5Pos.EnumGraph
