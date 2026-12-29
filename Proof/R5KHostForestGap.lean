import R5KHostForestStrip

/-! 高链的每个间隙可供真账逐次消费。前缀的高价和新段的原顶价给同一列放置。 -/
set_option autoImplicit false
noncomputable section
namespace R5KHostForest.Wire
open BTBMS QB.History.Phys R5KLowerRestart R5KLowerGap
open R5KLowerPrice.Bridge (stackCol)
open R5KWideTransfer Route FairRun Ordinal R5TRExtraComplete
open R5KFairOrdinary (M o)
open scoped Ordinal

variable {i j k n : ℕ}

theorem read (l : i < n+k) : Pointer (emit n k) Price.top.key (i+1) i := by
  by_cases a : i < n
  · obtain ⟨A,H,g,v,t,r⟩ := wire a
    refine ⟨A,H,?_,v,t,r⟩
    rw [emit,Tree.cols,List.getElem?_append_left (by rw [len]; omega)]
    exact g
  let z := i-n
  have h : z < k := by omega
  have p : i+1 - (n+1) = z := by omega
  refine ⟨line n z,price (i+1) 6,?_,?_,Nat.lt_succ_self _,?_⟩
  · rw [emit,Tree.cols,List.getElem?_append_right (by rw [len]; omega),len,p]
    simp [h]
  · rw [line,show n+z = i by omega]; simp [stackCol]
  change relKey 1 (price 1 6) ≤ _
  rw [fixedPrice, fixedPrice (i+1)]

theorem trace {q : Key} (l : i < j) (m : j ≤ n+k) (p : q ≤ Price.top.key) :
    Trace (emit n k) q j i := by
  have path (a : ℕ) (r : a < n+k) : Pointer (emit n k) q (a+1) a := by
    obtain ⟨A,H,g,v,t,e⟩ := read (n:=n) (k:=k) r
    exact ⟨A,H,g,v,t,p.trans e⟩
  induction j, l using Nat.le_induction with
  | base => exact .single (path i m)
  | succ j _ ih => exact .head (path _ m) (ih (by omega))

theorem display (n : ℕ) (L : Pack) (t : ℕ) (v : L.Read t) :
    route.Display t (emit n (route.graph t).width) L.rows := by
  refine ⟨unitSite,fun d hd => ?_⟩
  obtain ⟨_,_,p,h,w⟩ := v _ hd
  have b := h.bounds
  unfold Visible
  rw [inverse h w]
  apply trace b.1 (by omega)
  obtain ⟨_,_,e,l,_⟩ := h
  exact (show R5KLowerRestart.tag unitSite p ≤ Price.top by rw [tag_unit]; exact l.trans (bound _ _ e))

theorem interval (n k : ℕ) : IsStd (emit n k) ∧ emit n k < strip (n+1) ∧ strip n ≤ emit n k := by
  have r := reach n k
  have s := (chain (n+1)).property
  have u := r.reach.std s
  refine ⟨u,R5KUpper.reach_lt s (by simp [strip,Tree.empty]) r,R5KUpper.reach_le u ?_⟩
  apply reach_atom u
  apply R4Prefix.AtomPrefix.columns
  rw [R4Validity.columns,R4Validity.columns,emit,Tree.cols]
  exact (List.prefix_append ..).map _

theorem step (n : ℕ) : Step (chain (n+1)) (chain n) := by
  refine ⟨(interval n 0).2.2.trans_lt (interval n 0).2.1,fun L => ?_⟩
  obtain ⟨k,u⟩ := L.late
  refine ⟨k,fun t b => ?_⟩
  obtain ⟨s,h,l⟩ := interval n (route.graph t).width
  exact ⟨u t b,⟨_,s⟩,h,l,display n _ _ (u t b)⟩

theorem stack_le : M * ω ≤ count R5KWideSeed.top := by
  letI := globalWO
  letI := o
  open R5KWideSeed in
    let f (i : Joint.Cell) : Nodes R5KWideSeed.top := ⟨(cut (stack i).val).here,
      (cut _).point,(native (E:=R5KWideSeed.top) i (Joint.start _)).lower (cut _).le⟩
    have inc (i j) (l : order i j) : R5KWideTransfer.earlier R5KWideSeed.top (f i) (f j) :=
      (cut (stack i).val).le.trans_lt (((cut (stack j).val).iff_lt _).mp (native i (Joint.can l)))
    exact Joint.size.ge.trans (RelEmbedding.ofMonotone f inc).ordinal_type_le

theorem beyond : count R5KWideSeed.top + ω ≤ count fourth := by
  apply ((isNormal_add_right _).le_iff_forall_le isSuccLimit_omega0).mpr
  intro i h
  obtain ⟨n,rfl⟩ := lt_omega0.mp h
  have l : count R5KWideSeed.top + (n : Ordinal.{0}) < count (chain (n+2)) := by
    clear h
    induction n with
    | zero =>
      rw [Nat.cast_zero,add_zero]
      exact growth ((step 1).lower (above 0).le)
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc,← Order.succ_eq_add_one]
      exact (Order.succ_le_iff.mpr ih).trans_lt (growth (step (n+2)))
  have u : (chain (n+3)).val < fourth.val :=
    R5KUpper.reach_lt (.seed 4) (by decide +kernel) (gate.reach.then_pos (.single (issue _)))
  have s := step (n+2)
  have t : Step fourth (chain (n+2)) := by
    refine ⟨s.1.trans u,fun L => ?_⟩
    obtain ⟨k,v⟩ := s.2 L
    refine ⟨k,fun t b => ?_⟩
    obtain ⟨a,F,h,g,w⟩ := v t b
    exact ⟨a,F,h.trans u,g,w⟩
  exact (l.trans (growth t)).le

end R5KHostForest.Wire
