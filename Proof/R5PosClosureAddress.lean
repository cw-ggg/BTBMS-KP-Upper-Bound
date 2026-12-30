import R5PosClosureGeneral
set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 22000000
noncomputable section
namespace R5Pos.ClosureGraph
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO
open OrdinalBridge.TbmsLower.Beyond (Brick Valid mass_reach op_le)
open scoped Ordinal
open R5Pos.Closure (H diag lower)
open R5Pos.EnumGraph (pair slide_pair Match Controlled)
open R5Pos.Graph (total)
open R5TRExtraComplete (globalWO)
variable {V X Y : Diagram} {m : List Diagram} {a θ β : Ordinal.{0}} {b : Brick}
open OrdinalBridge OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
open ForkGraph (digits run_digits)
open OrdinalBridge.TbmsLower.Beyond (gamma gamma_base)

def address (n : ℕ) := digits 4 ++ [n+2]

theorem literal : fromLimit 0 (digits 4) = top base nested := by rw [run_digits];cbv

theorem path : Path D (top base nested) := by rw [←literal];exact R5TriLower.via _

theorem child_eq (n : ℕ) : fromLimit 0 (address n) = op (top base nested) (n+2) := by
  rw [←literal];simp [address,fromLimit,run,List.foldl_append]

theorem prices (v : 0 < V.length) (p : Path D (top base V)) :
    R (op (top base V) 2) = cost (ω ^ gamma (R V)) (R V) ∧
    (∀ n : ℕ, R (op (top base V) (n+1+2)) = cost (ω ^ R (op (top base V) (n+2))) (R V)) := by
  have g : Path D (trunk base V) := p.trans (Path.append _ _)
  have r := (sound030.ofPath g).rows
  let s := joint base V r
  have e (n : ℕ) : s.rep (n+1) = V ++ block base V [s.rep n] := (s.rep_next n).trans (joint_eq r _)
  have y : s.rep 1 = trunk base V := by rw [s.rep_next,show s.rep 0 = [] from rfl,s.join_empty];rfl
  have h (n : ℕ) : R (op (top base V) (n+2)) = cost (ω ^ R (s.rep (n+1))) (R V) := by
    have q := p.next (n+2) ((sound030.ofPath p).always _)
    have t : Path D (s.rep (n+1)) := by
      cases n with
      | zero => rw [y];exact g
      | succ n => rw [←top_op p r];exact p.next _ ((sound030.ofPath p).always _)
    have ny : s.rep (n+1) ≠ [] := by rw [e];simp [List.length_pos_iff.mp v]
    rw [top_op p r,e] at q ⊢
    exact single_price v t ny q
  constructor
  · have eq : trunk base V = TbmsLower.Beyond.top V := by
      rw [←TbmsLower.Beyond.triad_eq];simp [trunk,floor,base,block,EnumGraph.pair,TbmsLower.Beyond.triad]
    rw [show 2=0+2 from rfl,h 0,y,eq,TbmsLower.Beyond.top_rank v (eq ▸ g)]
  intro n
  rw [h,top_op p r]

theorem rising (v : 0 < V.length) (p : Path D (top base V)) : StrictMono fun n : ℕ => R (op (top base V) (n+2)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have g : Path D (trunk base V) := p.trans (Path.append _ _)
  have r := (sound030.ofPath g).rows
  have e : op (top base V) (n+1+2) = V ++ block base V [op (top base V) (n+2)] := by
    rw [top_op p r,top_op p r]
    exact ((joint base V r).rep_next (n+2)).trans (joint_eq r _)
  have q := p.next (n+1+2) ((sound030.ofPath p).always _)
  rw [e] at q ⊢
  exact base_member v (by simp only [Valid,List.forall_mem_singleton];exact p.next _ ((sound030.ofPath p).always _))
    q List.mem_cons_self

theorem series_rank : StrictMono (fun n => R (fromLimit 0 (address n))) ∧
    (⨆ n, R (fromLimit 0 (address n))) = R (fromLimit 0 (digits 4)) ∧
    R (fromLimit 0 (digits 4)) = jump (R nested) ∧
    R (fromLimit 0 (address 0)) = cost (ω ^ gamma (R nested)) (R nested) ∧
    ∀ n : ℕ, R (fromLimit 0 (address (n+1))) = cost (ω ^ R (fromLimit 0 (address n))) (R nested) := by
  simp only [child_eq,literal]
  exact ⟨rising (by decide) path,(expand_lim (sound030.ofPath path) (by rw [top_cut];decide)).symm,
    top_rank (by decide) path,prices (by decide) path⟩

theorem bounds (n : ℕ) : R (fromLimit 0 EnumGraph.last) < R (fromLimit 0 (address n)) ∧
    R (fromLimit 0 (address n)) < R (fromLimit 0 (digits 4)) ∧
    R (fromLimit 0 (digits 4)) < total ∧ R (fromLimit 0 (digits 4)) < R OrdinalBridge.U := by
  have l : R nested < total := (EnumGraph.gap (by decide) EnumGraph.path).mpr
    (EnumGraph.literal ▸ (EnumGraph.bounds 0).2.2.1)
  rw [literal]
  refine ⟨?_,?_,(top_gap (by decide) path).mp l,(rank_lt_iff path Window.u_path).mpr (by decide +kernel)⟩
  · apply lt_of_lt_of_le _ (series_rank.1.monotone (Nat.zero_le n))
    rw [EnumGraph.last_eq,child_eq]
    let Z := EnumGraph.limit nested ++ [Line.mk 1 [21,23,24] []]
    have z : Z <+: op (top base nested) 2 := List.prefix_iff_eq_take.mpr (by simp only [Z,EnumGraph.limit_eq];cbv)
    have q := path.next 2 ((sound030.ofPath path).always _)
    exact ((rank_lt_iff EnumGraph.last_path (q.trans (Path.ofPrefix z))).mpr (by decide +kernel)).trans_le (Star.down q (Path.ofPrefix z))
  rw [child_eq];exact step_lt (sound030.ofPath path) ⟨by decide,_,rfl⟩

#print axioms series_rank
#print axioms bounds
end R5Pos.ClosureGraph
