import R5PosEnumHigher
set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 10000000
noncomputable section
namespace R5Pos.EnumGraph
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO
open OrdinalBridge.TbmsLower.Beyond (triad triadBrick triad_eq cap Brick Bounded Starts Valid bound_next block_fp)
open scoped Ordinal
open R5Pos.Enum (Base omegaBase familyD)
variable {V X Y : Diagram} {m : List Diagram} {a θ : Ordinal.{0}} {F : Base} {b : Brick}

def omegaBrick : Brick where
  part V := triad V ++ [Line.mk 1 [V.length+2,V.length+4] []]
  nz V := by simp
  size V X := by simp [triad]
  shift := by
    intro V X v L i e
    rw [List.map_append,show (triad V).map _ = triad X from triadBrick.shift v L i e]
    simp [pushLine,slide,e,show ¬V.length+2 < V.length+1 by omega,show ¬V.length+4 < V.length+1 by omega]
    all_goals omega

theorem omega_eq (V : Diagram) : V ++ omegaBrick.part V = limit V := by
  rw [limit_eq,VerticalGraph.fork_eq,←triad_eq,List.append_assoc];rfl

theorem match_omega : Match omegaBrick omegaBase := by
  constructor
  · intro a
    have f : (Enum.stage 0).diagonal (omegaBase.fn a) = omegaBase.fn a :=
      derivFamily_fp (f:=familyD) (i:=0) (Enum.stage 0).continuous a
    exact (congrArg (ω ^ ·) f.symm).trans (((match_stage 0).epsilon _ _).trans f)
  · intro V a v p h
    rw [omega_eq] at p ⊢
    change _ ≤ derivFamily familyD (a+1)
    rw [limit_rank v p,derivFamily_add_one]
    exact nfpFamily_le_fp (fun i => (Enum.stage i).continuous.monotone)
      ((Order.succ_le_succ h).trans (le_nfpFamily _ _))
      (fun i => (nfpFamily_fp (f:=familyD) (i:=i) (Enum.stage i).continuous _).le)
  intro V v p
  rw [omega_eq] at p ⊢
  rw [limit_rank v p]
  have g : nfpFamily familyD (Order.succ (R V)) ∈ Set.range (derivFamily familyD) := by
    rw [mem_range_derivFamily (fun i => (Enum.stage i).continuous)]
    exact fun i => nfpFamily_fp (f:=familyD) (i:=i) (Enum.stage i).continuous _
  obtain ⟨i,e⟩ := g
  exact ⟨i,(Order.succ_le_iff.mp (le_nfpFamily _ _)).trans_eq e.symm,e.le⟩

theorem cap_rank (ok : Match b F) (v : 0 < V.length) (p : Path D (cap V b)) :
    R (cap V b) = nfp F.fn (Order.succ (R V)) := by
  have base : R V < R (cap V b) := by
    apply proper_lt (sound030.ofPath p) ((List.prefix_append ..).trans (List.prefix_append ..))
    intro e
    have := congrArg List.length e
    simp [cap] at this
  have f := block_fp F.normal ok.lower v p
  refine le_antisymm ?_ (nfp_le_fp F.normal.monotone (Order.succ_le_iff.mpr base) f.le)
  have k := nfp_fp F.normal (Order.succ (R V))
  exact bound_next F.normal ok.upper v p (Order.succ_le_iff.mp (le_nfp _ _)) k
    ((congrArg (ω ^ ·) k.symm).trans ((ok.eps _).trans k))

#print axioms cap_rank
#print axioms match_omega
end R5Pos.EnumGraph
