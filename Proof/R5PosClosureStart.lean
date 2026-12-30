import R5PosClosureGap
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
open OrdinalBridge.TbmsLower.Beyond (triad triadBrick)

def base : Brick where
  part V := [⟨1,[0,1,V.length+1],[]⟩]
  nz _ := by simp
  size _ _ := rfl
  shift := by
    intro V X v L i e
    simp [pushLine,slide,e,show 1 < V.length+1 by omega];omega

theorem initial : asBrick base [[]] = triadBrick := by
  suffices h : (asBrick base [[]]).part = triadBrick.part by
    generalize asBrick base [[]] = b at h ⊢
    generalize triadBrick = a at h ⊢
    cases a;cases b;congr
  funext V;rfl

theorem first_big (py : Path D Y) (ny : Y ≠ []) : ω ≤ mass (m++[Y]) := by
  have p : 0 < R Y := by rw [←rank_empty];exact proper_lt (sound030.ofPath py) List.nil_prefix (Ne.symm ny)
  rw [mass_app,mass,mass,add_zero]
  apply le_trans _ le_add_self
  simpa only [opow_one] using opow_le_opow_right omega0_pos (Order.one_le_iff_ne_zero.mpr p.ne')

theorem count (g : Valid m) (hm : mass m = 1+θ) :
    Match (asBrick base m) (H θ) ∧ (θ ≠ 0 → ∀ {V : Diagram}, 0 < V.length → Path D (V ++ block base V m) →
      R (V ++ block base V m) = cost θ (R V)) := by
  induction θ using WellFoundedLT.induction generalizing m with
  | ind d ih =>
    cases m using List.reverseRecOn with
    | nil => rw [mass] at hm;exact ((zero_lt_one.trans_le le_self_add).ne hm).elim
    | append_singleton P Y =>
      simp only [Valid,List.forall_mem_append,List.forall_mem_singleton] at g
      by_cases ny : Y = []
      · subst Y
        rw [mass_app,mass,mass,rank_empty,opow_zero,add_zero] at hm
        by_cases e : P = []
        · subst P
          rw [mass,zero_add] at hm
          have t : d = 0 := add_left_cancel (hm.symm.trans (add_zero _).symm)
          rw [List.nil_append,initial,t];exact ⟨origin,fun f => (f rfl).elim⟩
        have ep := (Ordinal.add_sub_cancel_of_le (Order.one_le_iff_ne_zero.mpr (mass_pos e).ne')).symm
        have t : d = mass P - 1 + 1 := add_left_cancel (hm.symm.trans (by rw [←add_assoc,←ep]))
        have s := (ih _ ((lt_add_one _).trans_eq t.symm) g.1 ep).1
        refine ⟨?_,?_⟩
        · rw [empty_seat,t,Closure.succ];exact s.up
        intro _ V v p
        change Path D (V ++ (asBrick base (P++[[]])).part V) at p
        change R (V ++ (asBrick base (P++[[]])).part V) = _
        rw [empty_seat,EnumGraph.upgrade_eq] at p ⊢
        rw [EnumGraph.top_rank s v p,t,cost_succ]
      have pos : 1 < mass (P++[Y]) := one_lt_omega0.trans_le (first_big g.2 ny)
      have nz : d ≠ 0 := by intro e;rw [hm,e,add_zero] at pos;exact lt_irrefl _ pos
      suffices t : ∀ {V : Diagram}, 0 < V.length → Path D (V ++ block base V (P++[Y])) →
          R (V ++ block base V (P++[Y])) = cost d (R V) from ⟨of_rank nz t,fun _ => t⟩
      intro V v p
      have snd := sound030.ofPath p
      have sup := expand_lim snd (seat_step v g.2 ny p 0).1
      have children (n : ℕ) (a : Ordinal.{0}) (ha : a < d) :
          ∃ j ≥ n, ∃ u < d, a < u ∧ R (op (V ++ block base V (P++[Y])) (j+2)) = cost u (R V) := by
        have h : 1 + a < mass (P++[Y]) := (add_lt_add_right ha _).trans_eq hm.symm
        obtain ⟨j,l,w⟩ := mass_reach g.2 ny h n
        obtain ⟨r,rfl,e⟩ := (seat_step v g.2 ny p j).2
        let r := if (active Y).pivot = 0 then j+2 else 1
        let Q := P ++ List.replicate r (op Y (j+2))
        have eq : mass Q = 1 + (mass Q - 1) := (Ordinal.add_sub_cancel_of_le (le_self_add.trans w.le)).symm
        have h0 : a < mass Q - 1 := (add_lt_add_iff_left _).mp (w.trans_eq eq)
        have h1 : mass Q - 1 < d := (add_lt_add_iff_left _).mp (eq.symm.trans_lt ((mass_down P g.2 ny (j+2) r).trans_eq hm))
        have small : Valid Q := by
          rw [Valid,show Q=_ from rfl,List.forall_mem_append,List.forall_mem_replicate]
          exact ⟨g.1,.inr (g.2.next _ ((sound030.ofPath g.2).always _))⟩
        have q := p.next (j+2) (snd.always _)
        rw [e] at q
        refine ⟨j,l,_,h1,h0,?_⟩
        rw [e];exact (ih _ h1 small eq).2 h0.ne_bot v q
      refine le_antisymm ?_ ?_
      · rw [sup]
        apply Ordinal.iSup_le
        intro n
        obtain ⟨j,l,u,h,_,e⟩ := children n 0 nz.bot_lt
        apply le_trans (op_le p (Nat.add_le_add_right l 2))
        rw [e]
        exact nfpFamily_le_fp (f:=lower _) (fun i => (H i.val).continuous.monotone)
          (le_nfpFamily _ _) (fun i => (cost_fixed (i.property.trans h) _).le)
      apply nfpFamily_le_fp (f:=lower _) (fun i => (H i.val).continuous.monotone)
        (Order.succ_le_iff.mpr (block_strict p))
      intro i
      change (H i.val).diagonal _ ≤ _
      rw [sup,(H i.val).continuous.map_iSup bddAbove_of_small]
      apply Ordinal.iSup_le
      intro n
      obtain ⟨j,l,u,_,h,e⟩ := children n i.val i.property
      have fix := cost_fixed h (R V)
      rw [←e] at fix
      exact (((H i.val).continuous.monotone (op_le p (Nat.add_le_add_right l 2))).trans_eq fix).trans (Ordinal.le_iSup _ j)

#print axioms count
end R5Pos.ClosureGraph
