import OrdinalBridge.TbmsLadder

/-! Exact ranks of the finite blocks and their common limit. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO TBMS.PTO
open scoped Ordinal
noncomputable section

namespace Ladder
variable {V X Y : Diagram} {m : ℕ} {a : Ordinal.{0}}

/-- A rank in the range of `F` is present before the added tail. -/
def Starts (m : ℕ) (F : Ordinal.{0} → Ordinal.{0}) :=
  ∀ {V : Diagram}, 0 < V.length → Path IBLP.D (V ++ block V m) →
    ∃ d, R V < F d ∧ F d ≤ R (V ++ block V m)

theorem start_decor {F : Ordinal.{0} → Ordinal.{0}} (h : Starts m F)
    (v : 0 < V.length) (p : Path IBLP.D (decor V m Y)) :
    ∃ d, R V < F d ∧ F d ≤ R (decor V m Y) := by
  have sub : V ++ block V m <+: decor V m Y := List.prefix_append _ _
  obtain ⟨d,l,r⟩ := h v (p.trans (Path.ofPrefix sub))
  refine ⟨d,l,r.trans ?_⟩
  by_cases e : V ++ block V m = decor V m Y
  · rw [e]
  exact (proper_lt (sound030.ofPath p) sub e).le

/-- A positive pivot follows the tail. A zero pivot gives two copies,
so the index of the second is strictly above the first tail's index. -/
theorem lower_decor {F : Ordinal.{0} → Ordinal.{0}} (f : Order.IsNormal F) (b : Starts m F)
    (v : 0 < V.length) (py : Path IBLP.D Y) (p : Path IBLP.D (decor V m Y)) :
    F (R Y) ≤ R (decor V m Y) := by
  induction sy : R Y using WellFoundedLT.induction generalizing V Y with
  | ind d ih =>
    by_cases ny : Y = []
    · subst Y
      obtain ⟨i,_,hi⟩ := start_decor b v p
      rw [←sy,rank_empty]
      exact (f.monotone (show 0 ≤ i from bot_le)).trans hi
    have q : Path IBLP.D (V ++ block V m) := p.trans (Path.append _ _)
    have r := (sound030.ofPath q).rows
    rw [decor_join r] at p ⊢
    have sound := sound030.ofPath py
    have small (i) : R (op Y i) < d := (step_lt sound ⟨ny,i,rfl⟩).trans_eq sy
    have joint := sound030.ofPath p
    have n := (anchor V m r).has_more ny
    by_cases cut : (active Y).pivot = 0
    · let W := block V m ++ Y.dropLast.map (anchor V m r).ren
      have e : op ((anchor V m r).join Y) 2 = series V W 2 := flat_cases r (ne V m) py ny cut p 0
      have pk := p.next 2 (joint.always _)
      have lt := step_lt joint (Y:=op _ 2) ⟨n,2,rfl⟩
      rw [e] at pk lt
      have q1 : Path IBLP.D (series V W 1) := pk.trans (Path.append _ _)
      have q2 : Path IBLP.D (decor (series V W 1) m Y.dropLast) :=
        (copies_next v r Y.dropLast 1) ▸ pk
      have e1 : series V W 1 = decor V m Y.dropLast := copies_next v r Y.dropLast 0
      have lo : F (R Y.dropLast) ≤ R (series V W 1) := by
        rw [e1] at q1 ⊢
        exact ih _ (small 0) v (py.next 0 (sound.always _)) q1 rfl
      obtain ⟨i,l,h⟩ := start_decor b (by rw [series_len];omega) q2
      rw [show series V W 2 = _ from copies_next v r Y.dropLast 1] at lt
      rw [←sy,succ_eq sound ny cut]
      exact (f.monotone (Order.succ_le_iff.mpr (f.strictMono.lt_iff_lt.mp (lo.trans_lt l)))).trans
        (h.trans lt.le)
    rw [←sy,expand_lim sound (Nat.pos_of_ne_zero cut),f.map_iSup bddAbove_of_small]
    apply Ordinal.iSup_le_iff.mpr
    intro i
    have pk := p.next (i+2) (joint.always _)
    have lt := step_lt joint (Y:=op _ (i+2)) ⟨n,i+2,rfl⟩
    rw [pos_tail _ py (Nat.pos_of_ne_zero cut),←decor_join r] at pk lt
    exact (ih _ (small _) v (py.next _ (sound.always _)) pk rfl).trans lt.le

theorem block_fp {F : Ordinal.{0} → Ordinal.{0}} (f : Order.IsNormal F) (b : Starts m F)
    (v : 0 < V.length) (p : Path IBLP.D (V ++ block V (m+1))) :
    F (R (V ++ block V (m+1))) = R (V ++ block V (m+1)) := by
  have q := p
  rw [block_next] at q
  have g : Path IBLP.D (V ++ block V m) := q.trans (Path.append _ _)
  have r := (sound030.ofPath g).rows
  have joint := sound030.ofPath p
  refine le_antisymm ?_ f.strictMono.le_apply
  conv => lhs; rw [expand_lim joint (by rw [pivot];decide),f.map_iSup bddAbove_of_small]
  apply Ordinal.iSup_le_iff.mpr
  intro n
  have t := p.next (n+2) (joint.always _)
  have u := p.next (n+1+2) (joint.always _)
  have w := step_lt joint (Y:=op _ (n+1+2)) ⟨by simp [block],_,rfl⟩
  rw [block_op p r n] at t ⊢
  rw [block_op p r (n+1),Link.rep_next _ (n+2),←decor_join r] at u w
  exact (lower_decor f b v t u).trans w.le

theorem fixed_lower {θ β : Ordinal.{0}} (h : phi θ a = a) (l : β ≤ θ) : phi β a = a := by
  rcases l.eq_or_lt with rfl|l
  · exact h
  exact (congrArg (phi β) h.symm).trans ((phi_fp l).trans h)

theorem block_strict (p : Path IBLP.D (V ++ block V m)) : R V < R (V ++ block V m) := by
  apply proper_lt (sound030.ofPath p) (List.prefix_append _ _)
  intro eq
  have := congrArg List.length eq
  rw [List.length_append,len] at this
  omega

theorem block_fixed (v : 0 < V.length) (p : Path IBLP.D (V ++ block V m)) :
    phi m (R (V ++ block V m)) = R (V ++ block V m) := by
  induction m generalizing V with
  | zero =>
    rw [Nat.cast_zero,phi,if_pos rfl]
    change Path IBLP.D (after V) at p
    change ω ^ R (after V) = R (after V)
    rw [after_eq (List.ne_nil_of_length_pos v) p,epsilonAbove_fixed]
  | succ m ih =>
    rw [Nat.cast_succ]
    apply block_fp (phi_normal _) _ v p
    intro X x u
    have e : (m : Ordinal.{0}) + 1 ≠ 0 := (Order.lt_succ (m : Ordinal.{0})).ne_bot
    have r : R (X ++ block X m) ∈ Set.range (phi ((m : Ordinal.{0}) + 1)) := by
      rw [phi_pos_eq e,mem_range_derivFamily (f:=lower _) (fun i => phi_normal i)]
      intro i
      exact fixed_lower (ih x u) (Order.lt_succ_iff.mp i.property)
    obtain ⟨a,ha⟩ := r
    exact ⟨a,(block_strict u).trans_eq ha.symm,ha.le⟩

theorem block_rank (v : 0 < V.length) (p : Path IBLP.D (V ++ block V m)) :
    R (V ++ block V m) = nfp (phi m) (Order.succ (R V)) := by
  have u := nfp_le_fp (phi_normal _).monotone (Order.succ_le_iff.mpr (block_strict p)) (block_fixed v p).le
  refine le_antisymm ?_ u
  cases m with
  | zero =>
    rw [Nat.cast_zero,phi,if_pos rfl]
    change Path IBLP.D (after V) at p
    exact (after_eq (List.ne_nil_of_length_pos v) p).le
  | succ m =>
    rw [Nat.cast_succ]
    have f := nfp_fp (phi_normal ((m : Ordinal.{0})+1)) (Order.succ (R V))
    have pow := fixed_lower f (show (0 : Ordinal.{0}) ≤ m+1 from bot_le)
    rw [phi,if_pos rfl] at pow
    exact bound_next (phi_normal _) (bounded m) v p (Order.succ_le_iff.mp (le_nfp _ _)) f pow

theorem cell_rank (v : 0 < V.length) (p : Path IBLP.D (latch (after V) (cell V))) :
    R (latch (after V) (cell V)) = nfpFamily (lower ω) (Order.succ (R V)) := by
  let Z := latch (after V) (cell V)
  have base : R V < R Z := by
    refine proper_lt (sound030.ofPath p) ?_ ?_
    · exact ((List.prefix_append _ _).trans (List.prefix_append _ _)).trans (List.prefix_append _ _)
    intro e
    have := congrArg List.length e
    simp [Z,latch,cell,after] at this
  have pathBlock (n : ℕ) : Path IBLP.D (V ++ block V (n+2)) := by
    have q := p.next (n+2) ((sound030.ofPath p).always _)
    rw [full_latch p,cell_series v] at q
    exact q
  have lim : R Z = ⨆ n : ℕ, R (V ++ block V (n+2)) := by
    unfold Z; rw [limit_latch p]
    exact iSup_congr fun n => congrArg IBLP.Shift.R (cell_series v (n+2))
  have norm := fun i : Set.Iio (ω : Ordinal.{0}) => phi_normal i.val
  refine le_antisymm ?_ (nfpFamily_le_fp (fun i => (norm i).monotone)
    (Order.succ_le_iff.mpr base) ?_)
  · rw [lim,Ordinal.iSup_le_iff]
    intro n
    rw [block_rank v (pathBlock n)]
    exact nfp_le_fp (phi_normal _).monotone (le_nfpFamily _ _)
      (nfpFamily_fp (f:=lower ω) (i:=⟨_,natCast_lt_omega0 (n+2)⟩) (phi_normal _) _).le
  intro i
  obtain ⟨m,hm⟩ := lt_omega0.mp (show i.val < ω from i.property)
  change phi i.val (R Z) ≤ R Z
  conv => lhs; rw [lim,(phi_normal i.val).map_iSup bddAbove_of_small]
  apply Ordinal.iSup_le_iff.mpr
  intro n
  let d := n + m
  have l : R (V ++ block V (n+2)) ≤ R (V ++ block V (d+2)) := by
    have sub (a b : ℕ) (h : a ≤ b) : V ++ block V a <+: V ++ block V b := by
      induction h with
      | refl => exact List.prefix_refl _
      | step _ ih => rw [block_next];exact ih.trans (List.prefix_append _ _)
    by_cases e : V ++ block V (n+2) = V ++ block V (d+2)
    · rw [e]
    exact (proper_lt (sound030.ofPath (pathBlock d)) (sub _ _ (by unfold d;omega)) e).le
  have hi : i.val ≤ ((d+2 : ℕ) : Ordinal.{0}) := by
    rw [hm];exact Nat.cast_le.mpr (by unfold d;omega)
  have h := fixed_lower (block_fixed v (pathBlock d)) hi
  refine ((phi_normal _).monotone l).trans (h.le.trans ?_)
  rw [lim]
  exact Ordinal.le_iSup (fun j => R (V ++ block V (j+2))) d

end Ladder

/-- The two-row controller gives exactly the least fixed point of `eps`
strictly above the original rank. -/
theorem closed_rank {X : Diagram} (nx : X ≠ []) (p : Path IBLP.D (closedTop X)) :
    R (closedTop X) = nfp eps (Order.succ (R X)) := by
  have e : X ++ Ladder.block X 1 = closedTop X := by simp [Ladder.block,closedTop,after]
  rw [←e] at p ⊢
  rw [Ladder.block_rank (List.length_pos_iff.mpr nx) p,Nat.cast_one,phi_one]

theorem closed_lt_tbms {X : Diagram} (nx : X ≠ []) (p : Path IBLP.D (closedTop X))
    (hx : R X < type Before) : R (closedTop X) < type Before := by
  rw [closed_rank nx p]
  exact zetaNext_lt_tbms hx
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem closed_address : fromLimit 0 [2,1,1,1,1,1,1,1,2,0] = closedTop four := by
  change run op (fromLimit 0 [2]) (List.replicate 7 1 ++ [2,0]) = _
  rw [from02]
  cbv

theorem closed_path : Path IBLP.D (closedTop four) := by
  rw [←closed_address]
  change Path IBLP.D (run op (fromLimit 0 [2]) (List.replicate 7 1 ++ [2,0]))
  rw [from02]
  exact below_run Path.belowB _

theorem tbms_closed_lt : R (fromLimit 0 [2,1,1,1,1,1,1,1,2,0]) < type Before := by
  rw [closed_address]
  exact closed_lt_tbms (by decide) closed_path (YNext.one.trans_lt strict_bounds.1)

theorem peak_lt_closed : R (fromLimit 0 [2,1,1,1,1,1,1,1,2,0,1]) <
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,0]) := by
  change R (op (fromLimit 0 [2,1,1,1,1,1,1,1,2,0]) 1) < _
  rw [closed_address]
  exact step_lt (sound030.ofPath closed_path) ⟨by simp [closedTop],1,rfl⟩

#print axioms closed_lt_tbms
#print axioms tbms_closed_lt
#print axioms peak_lt_closed
theorem tbms_closed_rank : R (fromLimit 0 [2,1,1,1,1,1,1,1,2,0]) =
    nfp eps (Order.succ (R (fromLimit 0 [1]))) := by
  rw [closed_address,from01]
  exact closed_rank (by decide) closed_path

#print axioms tbms_closed_rank

theorem closed_lt_ladder : R (fromLimit 0 [2,1,1,1,1,1,1,1,2,0]) <
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,1,1]) := by
  rw [closed_address,Ladder.address]
  exact proper_lt (sound030.ofPath Ladder.path) (List.prefix_append _ _) (by decide)

theorem tbms_ladder_rank : R (fromLimit 0 [2,1,1,1,1,1,1,1,2,1,1]) =
    nfpFamily (lower ω) (Order.succ (R (fromLimit 0 [1]))) := by
  rw [Ladder.address,from01]
  exact Ladder.cell_rank (by decide) Ladder.path

theorem tbms_strict_window :
    R (fromLimit 0 ([2] ++ List.replicate 8 1)) < R (fromLimit 0 [2,1,1,1,1,1,1,1,2,0,1]) ∧
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,0,1]) < R (fromLimit 0 [2,1,1,1,1,1,1,1,2,0]) ∧
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,0]) < R (fromLimit 0 [2,1,1,1,1,1,1,1,2,1,1]) ∧
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,1,1]) < type Before ∧
    type Before < R (fromLimit 0 [2,2]) := by
  refine ⟨?_,peak_lt_closed,closed_lt_ladder,Ladder.tbms_ladder_lt,Upstream.tbms_window.2⟩
  change R (run op (fromLimit 0 [2]) (List.replicate 8 1)) < _
  rw [from02,at01_rank,Upstream.tbms_peak,from01]
  exact Ordinal.lt_iSup_iff.mpr ⟨2,epsilonAbove_lt _⟩

#print axioms closed_lt_ladder
#print axioms tbms_ladder_rank
#print axioms tbms_strict_window
end
end OrdinalBridge.TbmsLower
