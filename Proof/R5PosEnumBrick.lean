import R5PosEnumTop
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

open OrdinalBridge.TbmsLower.Beyond (triadBrick triad_bound triad_start enumerator diag diag_normal)
open R5Pos.Enum (stage gammaBase)

def pair (h u : ℕ) : Diagram := [⟨2,[0,1,h,u+1],[]⟩,⟨3,[0,1,h,u+1,u+2],[]⟩]

theorem slide_pair {c u : ℕ} (l : 1 < c) (j : c ≤ u+1) (h L i : ℕ) :
    (pair h u).map (pushLine (slide c L i)) = pair (slide c L i h) (u+i*L) := by
  have z : slide c L i 0 = 0 := if_pos (by omega)
  have o : slide c L i 1 = 1 := if_pos l
  have e : slide c L i (u+1) = u+i*L+1 := by rw [slide,if_neg (by omega)];omega
  have t : slide c L i (u+2) = u+i*L+2 := by rw [slide,if_neg (by omega)];omega
  simp [pair,pushLine,z,o,e,t]

def upgrade (b : Brick) : Brick where
  part V := b.part V ++ pair (V.length+1) (V.length+(b.part V).length)
  nz V := by simp [pair]
  size V X := by simp [pair,b.size V X]
  shift := by
    intro V X v L i e
    rw [List.map_append,b.shift v L i e,slide_pair (by omega) (by omega)]
    rw [b.size V X,e,slide,if_neg (by omega)]
    congr 2 <;> omega

theorem upgrade_eq (b : Brick) (V : Diagram) : V ++ (upgrade b).part V = top b V := by
  simp [upgrade,top,trunk,floor,block,row,pair,Nat.add_assoc]

theorem Match.up (ok : Match b F) : Match (upgrade b) F.next := by
  constructor
  · intro a
    have f := deriv_fp F.continuous a
    exact (congrArg (ω ^ ·) f.symm).trans ((ok.epsilon _ _).trans f)
  · intro V a v p h
    rw [upgrade_eq] at p ⊢
    change _ ≤ deriv F.diagonal (a+1)
    rw [top_rank ok v p,deriv_add_one]
    exact nfp_monotone F.continuous.monotone (Order.succ_le_succ h)
  intro V v p
  rw [upgrade_eq] at p ⊢
  rw [top_rank ok v p]
  have m : price F (R V) ∈ Set.range (deriv F.diagonal) := by
    rw [mem_range_deriv F.continuous];exact nfp_fp F.continuous _
  obtain ⟨i,e⟩ := m
  exact ⟨i,(above _ _).trans_eq e.symm,e.le⟩

noncomputable def brick : ℕ → Brick
  | 0 => triadBrick
  | n+1 => upgrade (brick n)

theorem match_stage (n : ℕ) : Match (brick n) (stage n) := by
  induction n with
  | zero =>
    refine ⟨?_,triad_bound,triad_start⟩
    intro a
    have l : 0 < enumerator a := gammaBase.pos.trans_le (gammaBase.normal.monotone bot_le)
    have h := OrdinalBridge.TbmsLower.phi_fp (a:=0) l
    rw [OrdinalBridge.TbmsLower.phi,if_pos rfl,show OrdinalBridge.TbmsLower.phi (enumerator a) 0 = enumerator a from
      deriv_fp diag_normal a] at h
    exact h
  | succ n ih => exact ih.up

#print axioms match_stage
end R5Pos.EnumGraph
