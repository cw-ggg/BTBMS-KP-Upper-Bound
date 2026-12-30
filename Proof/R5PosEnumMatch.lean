import R5PosEnumSeats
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

structure Match (b : Brick) (F : Base) : Prop where
  eps : ∀ a, ω ^ F.fn a = F.fn a
  upper : Bounded b F.fn
  lower : Starts b F.fn

theorem Match.epsilon (g : Match b F) (θ a : Ordinal.{0}) : ω ^ F.level θ a = F.level θ a := by
  rcases eq_or_ne θ 0 with rfl|l
  · rw [F.zero];exact g.eps _
  have t := F.fp (a:=a) (show 0 < θ from l.bot_lt)
  rw [F.zero] at t
  exact (congrArg (ω ^ ·) t.symm).trans ((g.eps _).trans t)

theorem bounded (ok : Match b F) (m : List Diagram) (g : Valid m) : Bounded (asBrick b m) (F.level (mass m)) := by
  induction hm : mass m using WellFoundedLT.induction generalizing m with
  | ind d ih =>
    cases m using List.reverseRecOn with
    | nil => subst d;rw [mass,F.zero];exact ok.upper
    | append_singleton P Y =>
      simp only [Valid,List.forall_mem_append,List.forall_mem_singleton] at g
      intro V a v p h
      have l := h.trans_lt ((F.regular _).strictMono (Order.lt_succ a))
      by_cases ny : Y = []
      · subst Y
        have u := (mass_pop P).trans_eq hm
        change Path IBLP.D (V ++ block b V (P++[[]])) at p
        change R (V ++ block b V (P++[[]])) ≤ _
        rw [cap_eq] at p ⊢
        exact bound_next (F.regular _) (ih _ u _ g.1 rfl) v p l (F.fp u) (ok.epsilon _ _)
      change Path IBLP.D (V ++ block b V (P++[Y])) at p
      change R (V ++ block b V (P++[Y])) ≤ _
      rw [expand_lim (sound030.ofPath p) (seat_step v g.2 ny p 0).1]
      apply Ordinal.iSup_le_iff.mpr
      intro n
      have q := p.next (n+2) ((sound030.ofPath p).always _)
      obtain ⟨j,_,r⟩ := (seat_step v g.2 ny p n).2
      rw [r] at q ⊢
      have u := (mass_down P g.2 ny (n+2) j).trans_eq hm
      have small : Valid (P ++ List.replicate j (op Y (n+2))) := by
        rw [Valid,List.forall_mem_append,List.forall_mem_replicate]
        exact ⟨g.1,.inr (g.2.next _ ((sound030.ofPath g.2).always _))⟩
      exact (ih _ u _ small rfl v q (a:=R V) (F.regular _).strictMono.le_apply).trans
        (((F.regular _).monotone (Order.succ_le_iff.mpr l)).trans_eq (F.fp u))

theorem block_strict (p : Path IBLP.D (V ++ block b V m)) : R V < R (V ++ block b V m) := by
  apply proper_lt (sound030.ofPath p) (List.prefix_append _ _)
  intro eq
  have := congrArg List.length eq
  rw [List.length_append] at this
  have := List.length_pos_iff.mpr (ne b V m)
  omega

theorem block_fixed (ok : Match b F) (v : 0 < V.length) (g : Valid m) (p : Path IBLP.D (V ++ block b V m))
    (h : θ < mass m) : F.level θ (R (V ++ block b V m)) = R (V ++ block b V m) := by
  induction hm : mass m using WellFoundedLT.induction generalizing m V θ with
  | ind d ih =>
    cases m using List.reverseRecOn with
    | nil => exact (not_lt_of_ge (show mass [] ≤ θ from bot_le) h).elim
    | append_singleton P Y =>
      simp only [Valid,List.forall_mem_append,List.forall_mem_singleton] at g
      by_cases ny : Y = []
      · subst Y
        have u := (mass_pop P).trans_eq hm
        rw [mass_app,mass,rank_empty,opow_zero,mass,add_zero] at h
        apply F.descend (θ:=mass P) _ (Order.lt_succ_iff.mp h)
        rw [cap_eq] at p ⊢
        apply block_fp (F.regular _) _ v p
        intro X x t
        change Path IBLP.D (X ++ block b X P) at t
        by_cases z : mass P = 0
        · rw [z,F.zero]
          cases P with
          | nil => exact ok.lower x t
          | cons Y P => exact ((show 0 < mass (Y::P) from (opow_pos _ omega0_pos).trans_le le_self_add).ne' z).elim
        have r : R (X ++ block b X P) ∈ Set.range (F.level (mass P)) := by
          rw [F.above z,mem_range_derivFamily (f:=F.lower _) (fun i => F.regular i)]
          intro i
          exact ih _ u x g.1 t i.property rfl
        obtain ⟨a,ha⟩ := r
        exact ⟨a,(block_strict t).trans_eq ha.symm,ha.le⟩
      have snd := sound030.ofPath p
      refine le_antisymm ?_ (F.regular _).strictMono.le_apply
      conv => lhs; rw [expand_lim snd (seat_step v g.2 ny p 0).1,(F.regular θ).map_iSup bddAbove_of_small]
      apply Ordinal.iSup_le_iff.mpr
      intro n
      obtain ⟨j,l,w⟩ := mass_reach g.2 ny h n
      have q := p.next (j+2) (snd.always _)
      have o := op_le p (Nat.add_le_add_right l 2)
      have b := step_lt snd (Y:=op _ (j+2)) ⟨List.ne_nil_of_length_pos (by rw [List.length_append];omega),_,rfl⟩
      obtain ⟨r,rfl,e⟩ := (seat_step v g.2 ny p j).2
      rw [e] at q o b
      have u := (mass_down P g.2 ny (j+2) (if (active Y).pivot = 0 then j+2 else 1)).trans_eq hm
      have small : Valid (P ++ List.replicate (if (active Y).pivot = 0 then j+2 else 1) (op Y (j+2))) := by
        rw [Valid,List.forall_mem_append,List.forall_mem_replicate]
        exact ⟨g.1,.inr (g.2.next _ ((sound030.ofPath g.2).always _))⟩
      exact ((F.regular _).monotone o).trans ((ih _ u v small q w rfl).le.trans b.le)

#print axioms block_fixed
#print axioms bounded

end R5Pos.EnumGraph
