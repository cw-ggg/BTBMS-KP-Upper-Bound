import R5PosUniformSeed
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 15000000
noncomputable section
namespace R5Pos.Uniform.Scale
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO
open OrdinalBridge.TbmsLower.Beyond (Brick Valid mass_reach op_le)
open scoped Ordinal
open R5Pos.Enum (Base)
open R5Pos.EnumGraph (pair slide_pair Match Controlled)
open R5Pos.Graph (total)
open R5TRExtraComplete (globalWO)
variable {V X Y : Diagram} {m : List Diagram} {a θ β : Ordinal.{0}} {b : Brick}
open ClosureGraph (block asBrick seat_step block_strict mass_pos empty_seat)
variable (S : Scale)

abbrev cost (θ a : Ordinal.{0}) := nfpFamily (S.lower θ) (Order.succ a)

theorem cost_fixed (h : β < θ) (a : Ordinal.{0}) : S.diag β (S.cost θ a) = S.cost θ a :=
  nfpFamily_fp (f:=S.lower θ) (i:=⟨β,h⟩) (S.H β).continuous _

theorem cost_gt (θ a : Ordinal.{0}) : a < S.cost θ a := Order.succ_le_iff.mp (le_nfpFamily _ _)

theorem of_rank {d : Ordinal.{0}} {c : Brick} (ok : Match c (S.H d)) (lt : d < θ)
    (rank : ∀ {V : Diagram}, 0 < V.length → Path D (V ++ b.part V) → R (V ++ b.part V) = S.cost θ (R V)) :
    Match b (S.H θ) := by
  have h := lt.ne_bot
  constructor
  · intro a
    have f := S.fp lt a
    exact (congrArg (ω ^ ·) f.symm).trans ((ok.epsilon _ _).trans f)
  · intro V a v p z
    rw [rank v p]
    rw [S.above h] at z ⊢
    rw [derivFamily_add_one]
    exact nfpFamily_le_fp (f:=S.lower θ) (fun i => (S.H i.val).continuous.monotone)
      ((Order.succ_le_succ z).trans (le_nfpFamily _ _))
      (fun i => (nfpFamily_fp (f:=S.lower θ) (i:=i) (S.H i.val).continuous _).le)
  intro V v p
  rw [rank v p,S.above h]
  have r : S.cost θ (R V) ∈ Set.range (derivFamily (S.lower θ)) := by
    rw [mem_range_derivFamily (f:=S.lower θ) (fun i => (S.H i.val).continuous)]
    exact fun i => S.cost_fixed i.property _
  obtain ⟨i,e⟩ := r
  exact ⟨i,(S.cost_gt _ _).trans_eq e.symm,e.le⟩

theorem cost_succ (θ a : Ordinal.{0}) : S.cost (θ+1) a = EnumGraph.price (S.H θ) a := by
  refine le_antisymm ?_ (nfp_le_fp (S.H θ).continuous.monotone (le_nfpFamily _ _)
    (S.cost_fixed (θ:=θ+1) (Order.lt_succ θ) a).le)
  apply nfpFamily_le_fp (f:=S.lower (θ+1)) (fun i => (S.H i.val).continuous.monotone) (le_nfp _ _)
  intro i
  exact (S.descend (nfp_fp (S.H θ).continuous _) (Order.lt_succ_iff.mp i.property)).le

/-- 只需初始图块与初始层相配。追加的图块按内尾的质量相加。 -/

theorem evaluate (ok : Match b (S.H θ)) (g : Valid m) :
    Match (asBrick b m) (S.H (θ+mass m)) ∧
    (m ≠ [] → ∀ {V : Diagram}, 0 < V.length → Path D (V ++ block b V m) →
      R (V ++ block b V m) = S.cost (θ+mass m) (R V)) := by
  induction hm : mass m using WellFoundedLT.induction generalizing m with
  | ind d ih =>
    cases m using List.reverseRecOn with
    | nil => rw [←hm,mass,add_zero];exact ⟨ok,fun h => (h rfl).elim⟩
    | append_singleton P Y =>
      simp only [Valid,List.forall_mem_append,List.forall_mem_singleton] at g
      have pos : θ < θ+d := lt_add_of_pos_right _ ((mass_pos (m:=P++[Y]) (by simp)).trans_eq hm)
      suffices t : ∀ {V : Diagram}, 0 < V.length → Path D (V ++ block b V (P++[Y])) →
          R (V ++ block b V (P++[Y])) = S.cost (θ+d) (R V) from ⟨S.of_rank ok pos t,fun _ => t⟩
      intro V v p
      by_cases ny : Y = []
      · subst Y
        have base := (ih _ ((mass_pop P).trans_eq hm) g.1 rfl).1
        change Path D (V ++ (asBrick b (P++[[]])).part V) at p
        change R (V ++ (asBrick b (P++[[]])).part V) = _
        rw [empty_seat,EnumGraph.upgrade_eq] at p ⊢
        rw [EnumGraph.top_rank base v p,←hm,mass_app,mass,rank_empty,opow_zero,mass,add_zero,←add_assoc,S.cost_succ]
      have snd := sound030.ofPath p
      have sup := expand_lim snd (seat_step v g.2 ny p 0).1
      have children (n : ℕ) :
          ∃ u, θ+u < θ+d ∧ R (op (V ++ block b V (P++[Y])) (n+2)) = S.cost (θ+u) (R V) ∧
            u = mass (P ++ List.replicate (if (active Y).pivot = 0 then n+2 else 1) (op Y (n+2))) := by
        obtain ⟨j,rfl,e⟩ := (seat_step v g.2 ny p n).2
        let r := if (active Y).pivot = 0 then n+2 else 1
        have q := p.next (n+2) (snd.always _)
        rw [e] at q ⊢
        have u := (mass_down P g.2 ny (n+2) r).trans_eq hm
        have small : Valid (P ++ List.replicate r (op Y (n+2))) := by
          rw [Valid,List.forall_mem_append,List.forall_mem_replicate]
          exact ⟨g.1,.inr (g.2.next _ ((sound030.ofPath g.2).always _))⟩
        exact ⟨_,add_lt_add_right u _,(ih _ u small rfl).2 (by simp [r];split <;> omega) v q,rfl⟩
      refine le_antisymm ?_ ?_
      · rw [sup]
        apply Ordinal.iSup_le
        intro n
        obtain ⟨u,l,e,_⟩ := children n
        rw [e]
        exact nfpFamily_le_fp (f:=S.lower _) (fun i => (S.H i.val).continuous.monotone)
          (le_nfpFamily _ _) (fun i => (S.cost_fixed (i.property.trans l) _).le)
      apply nfpFamily_le_fp (f:=S.lower _) (fun i => (S.H i.val).continuous.monotone)
        (Order.succ_le_iff.mpr (block_strict p))
      intro i
      change (S.H i.val).diagonal _ ≤ _
      rw [sup,(S.H i.val).continuous.map_iSup bddAbove_of_small]
      apply Ordinal.iSup_le
      intro n
      have z : i.val < θ + mass (P++[Y]) := i.property.trans_eq (congrArg (θ+·) hm.symm)
      have z' : i.val - θ < mass (P++[Y]) := by
        by_cases l : θ ≤ i.val
        · apply lt_of_not_ge; intro he
          exact z.not_ge ((add_le_add_right he θ).trans_eq (Ordinal.add_sub_cancel_of_le l))
        rw [Ordinal.sub_eq_zero_iff_le.mpr (not_le.mp l).le];exact mass_pos (by simp)
      obtain ⟨j,l,w⟩ := mass_reach g.2 ny z' n
      obtain ⟨u,_,e,f⟩ := children j
      have a : i.val < θ + u := by
        rw [f]
        exact (Ordinal.le_add_sub i.val θ).trans_lt (add_lt_add_right w θ)
      have t := op_le p (Nat.add_le_add_right l 2)
      have fix := S.cost_fixed a (R V)
      rw [←e] at fix
      exact (((S.H i.val).continuous.monotone t).trans_eq fix).trans (Ordinal.le_iSup _ j)

#print axioms evaluate
end R5Pos.Uniform.Scale
