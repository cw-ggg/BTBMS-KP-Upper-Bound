import R5PosClosureLater
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 6200000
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
open VerticalGraph (member_bound small)
variable {P : List Diagram}

theorem base_member (v : 0 < V.length) (g : Valid m) (p : Path D (V ++ block base V m))
    (h : X ∈ m) : R X < R (V ++ block base V m) := by
  by_cases n : X = []
  · rw [n,rank_empty];exact bot_le.trans_lt (block_strict p)
  have t : ω ≤ mass m := by
    have q : ω ≤ ω ^ R X := by simpa only [List.nil_append,mass,add_zero] using first_big (m:=[]) (g _ h) n
    have e (l : List Diagram) (x : X ∈ l) : ω ^ R X ≤ mass l := by
      induction l with
      | nil => contradiction
      | cons A L ih =>
        rw [mass]
        rcases List.mem_cons.mp x with rfl|x
        · exact le_self_add
        exact (ih x).trans le_add_self
    exact q.trans (e _ h)
  have r := (count g (one_add_of_omega0_le t).symm).2 (omega0_pos.trans_le t).ne' v p
  apply ((member_bound h).trans ((cost_ge _ _).trans_eq r.symm)).lt_of_ne
  exact fun e => (shorter base V h).ne (congrArg List.length (TR.same_rank (g X h) p e))

theorem base_control (nz : m ≠ []) (g : Valid m) (u : ∀ X ∈ m, R X < total) :
    Controlled (asBrick base m) (H (mass m - 1)) := by
  have e := (Ordinal.add_sub_cancel_of_le (Order.one_le_iff_ne_zero.mpr (mass_pos nz).ne')).symm
  exact ⟨(count g e).1,Closure.closed globalWO ((Ordinal.sub_le_self ..).trans_lt (small u))⟩

theorem base_gap (nz : m ≠ []) (v : V ≠ []) (g : Valid m) (e : Valid P)
    (q : Path D Y) (p : Path D (join base V m P Y)) :
    R (join base V m P Y) < total ↔
      R V < total ∧ R Y < total ∧ (∀ X ∈ m, R X < total) ∧ ∀ X ∈ P, R X < total := by
  have s := Path.ofPrefix (join_prefix base V m P Y)
  constructor
  · intro l
    have u : ∀ X ∈ m, R X < total := fun _ i =>
      (base_member (List.length_pos_iff.mpr v) g (p.trans s) i).trans ((Star.down p s).trans_lt l)
    obtain ⟨a,c,d⟩ := (EnumGraph.decor_gap (base_control nz g u) v e q p).mp l
    exact ⟨a,c,u,d⟩
  rintro ⟨a,c,u,d⟩
  exact (EnumGraph.decor_gap (base_control nz g u) v e q p).mpr ⟨a,c,d⟩

theorem base_ne (nz : m ≠ []) (v : V ≠ []) (g : Valid m) (e : Valid P)
    (q : Path D Y) (p : Path D (join base V m P Y)) : R (join base V m P Y) ≠ total := by
  intro f
  have s := Path.ofPrefix (join_prefix base V m P Y)
  have u : ∀ X ∈ m, R X < total := fun _ i =>
    (base_member (List.length_pos_iff.mpr v) g (p.trans s) i).trans_le ((Star.down p s).trans_eq f)
  exact EnumGraph.decor_ne (base_control nz g u) v e q p f

theorem cost_gap (h : θ < total) (a : Ordinal.{0}) : cost θ a < total ↔ a < total :=
  ⟨fun l => (cost_gt _ _).trans l, Closure.strict globalWO h⟩

theorem exact_base (v : 0 < V.length) (g : Valid m) (p : Path D (V ++ block base V m))
    (h : ω ≤ mass m) : R (V ++ block base V m) = cost (mass m) (R V) :=
  (count g (one_add_of_omega0_le h).symm).2 (omega0_pos.trans_le h).ne' v p

#print axioms base_gap
#print axioms base_ne
#print axioms exact_base
end R5Pos.ClosureGraph
