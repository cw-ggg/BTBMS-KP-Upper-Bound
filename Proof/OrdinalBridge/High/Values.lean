import OrdinalBridge.High.Third

/-! Exact evaluation of the tails attached at the first period-three row. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO TBMS.PTO
open scoped Ordinal
open Beyond (Brick Valid Bounded mass_reach op_le)
noncomputable section
variable {B : Brick} {V Y : Diagram} {m : List Diagram} {F : Seed} {P : Piece} {G : Family}

def Closes (P : Piece) (G : Family) := ∀ {B : Brick} {F : Seed}, Regular B F →
  ∀ {V : Diagram}, 0 < V.length → Path IBLP.D (V ++ B.part V ++ P.rows (V.length+1) (V ++ B.part V).length) →
    ∀ i, (G.atKey i).act F (R (V ++ B.part V ++ P.rows (V.length+1) (V ++ B.part V).length)) =
      R (V ++ B.part V ++ P.rows (V.length+1) (V ++ B.part V).length)

theorem regular (c : Controls P G) (cl : Closes P G) (r : Regular B F) (g : Valid m) :
    Regular (build P B m) (level G F (mass m)) := by
  induction hm : mass m using WellFoundedLT.induction generalizing m with
  | ind d ih =>
    cases m using List.reverseRecOn with
    | nil =>
      subst d
      change Regular (build P B []) (level G F 0)
      rw [level_zero];exact r
    | append_singleton M Y =>
      simp only [Valid,List.forall_mem_append,List.forall_mem_singleton] at g
      have u : mass M < d := by
        rw [←hm,mass_app,mass,mass,add_zero];exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
      constructor
      · rw [←hm];exact c.upper r.bound (by simpa only [Valid,List.forall_mem_append,List.forall_mem_singleton] using g)
      intro V v p
      change Path IBLP.D (V ++ parts P B V (M++[Y])) at p
      change R (V ++ parts P B V (M++[Y])) ∈ _
      rw [level_pos G F u.ne_bot,mem_range_derivFamily (f:=lower G F d) (fun i => (G.atKey i.2).norm _)]
      by_cases ny : Y = []
      · subst Y
        have prev := ih _ u g.1 rfl
        have e : V ++ parts P B V (M++[[]]) = V ++ (build P B M).part V ++
            P.rows (V.length+1) (V ++ (build P B M).part V).length := by
          rw [lastPack,pack,List.map_nil,List.append_nil];rfl
        rw [e] at p ⊢
        rintro ⟨i,j⟩
        have hi := i.property.trans_eq hm.symm
        rw [mass_app,mass,rank_empty,opow_zero,mass,add_zero] at hi
        have f := cl prev v p j
        change (G.atKey j).act (level G F i.val) _ = _
        rcases (Order.lt_succ_iff.mp hi).eq_or_lt with h|h
        · rw [h];exact f
        have z := (G.atKey j).fixed _ _ f
        exact (congrArg ((G.atKey j).act (level G F i.val)) z.symm).trans ((level_fp G F h j).trans z)
      let T := V ++ parts P B V (M++[Y])
      have s := sound030.ofPath p
      have lim := expand_lim s (pack_step P B v g.2 ny p 0).1
      have sub (n : ℕ) := (pack_step P B v g.2 ny p n).2
      have smaller (n j : ℕ) := (mass_down M g.2 ny (n+2) j).trans_eq hm
      have valid (n j : ℕ) : Valid (M ++ List.replicate j (op Y (n+2))) := by
        rw [Valid,List.forall_mem_append,List.forall_mem_replicate]
        exact ⟨g.1,.inr (g.2.next _ ((sound030.ofPath g.2).always _))⟩
      rintro ⟨i,key⟩
      change (G.atKey key).act (level G F i.val) (R T) = R T
      refine le_antisymm ?_ ((G.atKey key).norm _).strictMono.le_apply
      conv => lhs; rw [show R T = _ from lim,((G.atKey key).norm _).map_iSup bddAbove_of_small]
      apply Ordinal.iSup_le_iff.mpr
      intro n
      obtain ⟨j,l,w⟩ := mass_reach g.2 ny (i.property.trans_eq hm.symm) n
      have q := p.next (j+2) (s.always _)
      have o := op_le p (Nat.add_le_add_right l 2)
      have b := step_lt s (Y:=op _ (j+2)) ⟨List.ne_nil_of_length_pos (by rw [List.length_append];omega),_,rfl⟩
      obtain ⟨k,rfl,e⟩ := sub j
      rw [e] at q o b
      obtain ⟨a,ha⟩ := (ih _ (smaller j _) (valid j _) rfl).mem v q
      refine (((G.atKey key).norm _).monotone o).trans (le_trans ?_ b.le)
      exact ((congrArg ((G.atKey key).act (level G F i.val)) ha.symm).trans ((level_fp G F w key).trans ha)).le

theorem fixed (c : Controls P G) (cl : Closes P G) (r : Regular B F) (v : 0 < V.length)
    (p : Path IBLP.D (crown P B V)) : slope G F (R (crown P B V)) = R (crown P B V) := by
  have r0 := r
  have g : Path IBLP.D (stem P B V) := p.trans (Path.append _ _)
  have r := (sound030.ofPath g).rows
  let s := link P B V r
  have e (n : ℕ) : s.rep (n+1) = V ++ parts P B V [s.rep n] := (s.rep_next n).trans (link_eq r _)
  have path (n : ℕ) : Path IBLP.D (s.rep n) := by
    match n with
    | 0 => exact Path.ofPrefix List.nil_prefix
    | 1 => rw [s.rep_next,show s.rep 0 = [] from rfl,s.join_empty];exact g
    | n+2 => rw [←crown_op p r];exact p.next _ ((sound030.ofPath p).always _)
  have reg' (n : ℕ) := regular c cl r0 (m:=[s.rep n]) (by simpa [Valid] using path n)
  have pc (n : ℕ) : Path IBLP.D (V ++ parts P B V [s.rep n]) := (e n) ▸ path (n+1)
  have advance (n : ℕ) : slope G F (R (s.rep n)) ≤ R (s.rep (n+1)) := by
    rw [e]
    obtain ⟨a,ha⟩ := (reg' n).mem v (pc n)
    have l : R (s.rep n) ≤ mass [s.rep n] := by
      simpa [mass] using (show R (s.rep n) ≤ ω ^ R (s.rep n) from (isNormal_opow one_lt_omega0).strictMono.le_apply)
    exact ((slope_strict G F).monotone l).trans (((level G F _).norm.monotone bot_le).trans_eq ha)
  have lim := expand_lim (sound030.ofPath p) (by rw [pivot];decide)
  refine le_antisymm ?_ (slope_strict G F).le_apply
  conv => lhs; rw [lim,(slope_normal G F).map_iSup bddAbove_of_small]
  apply Ordinal.iSup_le_iff.mpr
  intro n
  have w := step_lt (sound030.ofPath p) (Y:=op _ (n+1+2)) ⟨by simp [crown],_,rfl⟩
  rw [crown_op p r (n+1)] at w
  rw [crown_op p r n]
  exact (advance (n+2)).trans w.le


theorem stack_inherit {a d b : Ordinal.{0}} (e : slope (stack d) F a = a) (l : b ≤ d) :
    slope (stack b) F a = a := by
  rcases l.eq_or_lt with rfl|h
  · exact e
  obtain ⟨i,g⟩ := stack_key h
  have p : 0 < a := (positive _ _ _ _).trans_eq e
  have t := level_fp (stack d) F (a:=0) p i
  rw [level_zero,g] at t
  exact (congrArg (slope (stack b) F) e.symm).trans (t.trans e)

theorem closes (g : Valid m) : Closes (bundle m) (stack (mass m)) := by
  induction hm : mass m using WellFoundedLT.induction generalizing m with
  | ind d ih =>
    intro B F r V v p i
    change Path IBLP.D (table V B m) at p
    change ((stack d).atKey i).act F (R (table V B m)) = R (table V B m)
    cases m using List.reverseRecOn with
    | nil =>
      subst d
      rcases stack_cases i with e|⟨b,h,_⟩
      · rw [e]
        have t := single_control r v p
        exact (congrArg F.fn t).trans ((nfp_fp F.norm _).trans t.symm)
      exact (not_lt_of_ge (show mass [] ≤ b from bot_le) h).elim
    | append_singleton M Y =>
      simp only [Valid,List.forall_mem_append,List.forall_mem_singleton] at g
      have u : mass M < d := by
        rw [←hm,mass_app,mass,mass,add_zero];exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
      by_cases ny : Y = []
      · subst Y
        rw [head_eq] at p ⊢
        have f := fixed (bundle_control g.1) (ih _ u g.1 rfl) r v p
        rcases stack_cases i with e|⟨b,h,e⟩
        · rw [e];exact (next (stack (mass M))).fixed _ _ f
        rw [e]
        have l := h.trans_eq hm.symm
        rw [mass_app,mass,rank_empty,opow_zero,mass,add_zero] at l
        exact stack_inherit f (Order.lt_succ_iff.mp l)
      have s := sound030.ofPath p
      have lim := expand_lim s (step v g.2 ny p 0).1
      refine le_antisymm ?_ (((stack d).atKey i).norm _).strictMono.le_apply
      conv => lhs;rw [lim,(((stack d).atKey i).norm _).map_iSup bddAbove_of_small]
      apply Ordinal.iSup_le_iff.mpr
      intro n
      have choose : ∃ j ≥ n, ∃ k : Keys (stack (mass (M ++ List.replicate
          (if (active Y).pivot = 0 then j+2 else 1) (op Y (j+2))))),
          (stack d).atKey i = (stack (mass (M ++ List.replicate
          (if (active Y).pivot = 0 then j+2 else 1) (op Y (j+2))))).atKey k := by
        rcases stack_cases i with e|⟨a,h,e⟩
        · refine ⟨n,le_rfl,?_⟩
          rw [e];exact (stack_base _).imp (fun _ h => h.symm)
        obtain ⟨j,l,w⟩ := mass_reach g.2 ny (h.trans_eq hm.symm) n
        obtain ⟨k,hk⟩ := stack_key w
        exact ⟨j,l,k,e.trans hk.symm⟩
      obtain ⟨j,l,k,hk⟩ := choose
      have q := p.next (j+2) (s.always _)
      have o := op_le p (Nat.add_le_add_right l 2)
      have b := step_lt s (Y:=op _ (j+2)) ⟨List.ne_nil_of_length_pos (by simp only [table,root,List.length_append];omega),_,rfl⟩
      obtain ⟨t,rfl,e⟩ := (step v g.2 ny p j).2
      rw [e] at q o b
      have smaller (t : ℕ) := (mass_down M g.2 ny (j+2) t).trans_eq hm
      have valid (t : ℕ) : Valid (M ++ List.replicate t (op Y (j+2))) := by
        rw [Valid,List.forall_mem_append,List.forall_mem_replicate]
        exact ⟨g.1,.inr (g.2.next _ ((sound030.ofPath g.2).always _))⟩
      rw [hk]
      exact ((((stack _).atKey k).norm _).monotone o).trans
        ((ih _ (smaller _) (valid _) rfl r v q k).le.trans b.le)

#print axioms closes

def price (a θ : Ordinal.{0}) := nfpFamily (fun i : Keys (stack θ) => ((stack θ).atKey i).act epsilon) (a+1)

theorem table_rank (g : Valid m) (p : Path IBLP.D (table four base m)) :
    R (table four base m) = price (R four) (mass m) := by
  have above : R four < R (table four base m) := by
    have pref : four <+: table four base m := (List.prefix_append ..).trans (List.prefix_append ..)
    apply proper_lt (sound030.ofPath p) pref
    intro h
    have l := congrArg List.length h
    have t := List.length_pos_iff.mpr (base.nz four)
    simp only [table,root,List.length_append] at l
    omega
  have v : 0 < four.length := by decide
  refine le_antisymm (bundle_control g base_regular.bound v p (Order.succ_le_iff.mp (le_nfpFamily _ _)) ?_)
    (nfpFamily_le_fp (fun i => (((stack (mass m)).atKey i).norm _).monotone)
      (Order.succ_le_iff.mpr above) (fun i => (closes g base_regular v p i).le))
  intro i
  exact nfpFamily_fp (f:=fun i : Keys (stack (mass m)) => ((stack (mass m)).atKey i).act epsilon)
    (i:=i) (((stack _).atKey i).norm _) _

def advance (a : Ordinal.{0}) := price (R (fromLimit 0 [1])) (ω ^ a)

theorem tail_rank (py : Path IBLP.D Y) (p : Path IBLP.D (pivotLink.join Y)) :
    R (pivotLink.join Y) = advance (R Y) := by
  rw [pivotJoin] at p ⊢
  rw [table_rank (by simpa [Valid] using py) p,advance,from01,mass,mass,add_zero]

theorem with01_rank : R with01 = advance (R (fromLimit 0 [1])) := by
  rw [with01_eq,from01]
  apply tail_rank
  · exact (reps_path 2).trans (Path.ofPrefix ⟨(pivotLink.rep 2).drop 4,by rfl⟩)
  exact (reps_path 2).trans (Path.ofPrefix ⟨(pivotLink.rep 2).drop 11,by rfl⟩)

theorem branch_rank (n : ℕ) : R (op second (n+2)) = advance^[n+2] 0 := by
  have rank (i : ℕ) : R (pivotLink.rep i) = advance^[i] 0 := by
    induction i with
    | zero => exact rank_empty
    | succ i ih =>
      rw [Link.rep_next,tail_rank (reps_path i) (reps_path (i+1)),ih,Function.iterate_succ_apply']
  rw [second_address,second_op];exact rank _

theorem second_rank : R second = ⨆ n : ℕ, advance^[n+2] 0 := by
  have p : Path IBLP.D second := by rw [second_address];exact second_path
  rw [expand_lim (sound030.ofPath p) (by rw [second_address];decide)]
  exact iSup_congr branch_rank

#print axioms table_rank
#print axioms with01_rank
#print axioms branch_rank
#print axioms second_rank
end
end OrdinalBridge.TbmsLower.Higher.Multi
