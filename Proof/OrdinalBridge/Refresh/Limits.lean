import OrdinalBridge.Refresh.Cross

/-! Exact strength of a strategy which always returns to a joined prefix.
The next width is unbounded and can be chosen after seeing the exit. -/
set_option autoImplicit false
namespace WeakRelay.LinkFair.Refresh
open OmegaY YNext.TreeBook Incoming Ordinal
open IBLP (Diagram D B)
open IBLP.Shift (R realizes rank_empty)
open OrdinalBridge.FairSeed (two two_bounds two_strict small_window)
open Relation (ReflTransGen)
open scoped Ordinal
noncomputable section
variable {K r k : ℕ} {p : Play K r} {a b : Point p} {Y Z : Diagram} {q : Frame → ℕ}

def Receipt (Y Z : Diagram) (b a : Point p) :=
  ∃ X t U W, IBLP.Path (attach Y) X ∧ R X < R (attach Y) ∧
    ReflTransGen (Paid b.table.width) (t,U) (a,X) ∧ Paid b.table.width (b,W) (t,U) ∧
    Bank (attach Z) b.table.width b W ∧ IBLP.Path X W ∧ R W < R X ∧
    IBLP.Path W (attach Z) ∧ R (attach Z) < R W

theorem Receipt.path (s : Receipt Y Z b a) :
    IBLP.Path (attach Y) (attach Z) ∧ R (attach Z) < R (attach Y) := by
  obtain ⟨_,_,_,_,t,r,_,_,_,u,i,v,j⟩ := s
  exact ⟨t.trans (u.trans v),j.trans (i.trans r)⟩

/-- Descent of the second component is forced by the two endpoint diagrams.
No internal choice of working rows can remove this cost. -/
theorem Receipt.local_drop (s : Receipt Y Z b a) (py : IBLP.Path D Y) (pz : IBLP.Path D Z)
    (u : IBLP.Path D (attach Y)) : R Z < R Y := by
  have ⟨d,h⟩ := s.path
  have no : ¬ IBLP.Path Z Y := by
    intro v
    rcases IBLP.WF030.pathCases (lift_path pz (u.trans d) v) with e|l
    · exact h.ne (congrArg R e)
    exact h.not_ge (IBLP.Shift.des_lt (IBLP.WF030.sound030.ofPath (u.trans d)) l).le
  rcases IBLP.WF030.sound030.comparable py pz with l|l
  · rcases IBLP.WF030.pathCases l with e|e
    · subst Z; exact (no (.here _)).elim
    exact IBLP.Shift.des_lt (IBLP.WF030.sound030.ofPath py) e
  exact (no l).elim

def Strategy (q : Frame → ℕ) (a : Point p) (Y : Diagram) :=
  ∃ S : Point p → Diagram → Prop, S a Y ∧
    ∀ {t W}, S t W → ∀ {b}, Exit q b t →
      ∃ Z, S b Z ∧ IBLP.Path D Z ∧ Receipt W Z b t

theorem cost (py : IBLP.Path D Y) (u : IBLP.Path D (attach Y)) (s : Strategy q a Y) : depth q a ≤ R Y := by
  obtain ⟨S,ini,step⟩ := s
  induction a using (exit_wf p q).induction generalizing Y with
  | h a ih =>
    rw [depth,Acc.rank_eq,Ordinal.iSup_le_iff]
    intro b
    obtain ⟨Z,t,pz,g⟩ := step ini b.property
    exact Order.succ_le_iff.mpr ((ih b.val b.property pz (u.trans g.path.1) t).trans_lt (g.local_drop py pz u))

theorem fund (py : IBLP.Path D Y) (p₀ : IBLP.Path D (attach Y)) (l : 1 + depth q a ≤ R Y) :
    Strategy q a Y := by
  refine ⟨fun t W => IBLP.Path D W ∧ IBLP.Path D (attach W) ∧ 1 + depth q t ≤ R W,
    ⟨py,p₀,l⟩,?_⟩
  rintro t W ⟨pw,pw',r⟩ b e
  have u := ((isNormal_add_right 1).strictMono (depth_lt e)).trans_le r
  obtain ⟨Z,d,v⟩ := realizes pw u.le
  have z := pw.trans d
  have nz : Z ≠ [] := by
    intro h
    have pos : 0 < R Z := v.symm ▸ (zero_lt_one.trans_le le_self_add)
    rw [h,rank_empty] at pos
    exact lt_irrefl _ pos
  have g := v.trans_lt u
  exact ⟨Z,⟨z,pw'.trans (lift_path pw pw' d),v.ge⟩,z,cross pw pw' z nz g e⟩

theorem fixed_large {α : Ordinal.{0}} (h : ω ^ α = α) : ω ≤ α := by
  have u : 0 < α := (opow_pos _ omega0_pos).trans_eq h
  exact (opow_one ω).symm.trans_le
    ((opow_le_opow_right omega0_pos (Order.one_le_iff_ne_zero.mpr u.ne')).trans_eq h)

theorem B_large : ω ≤ R B :=
  (fixed_large (PTO.Fair.gamma_fixed 0 0)).trans small_window.2.2.2.1.le

theorem exact_strategy (q : Frame → ℕ) (a : Point p) :
    Strategy q a B ↔ depth q a ≤ R B := by
  refine ⟨cost .belowB start.2.1,fun l => fund .belowB start.2.1 ?_⟩
  exact ((isNormal_add_right 1).monotone l).trans_eq (one_add_of_omega0_le B_large)

theorem all_one (q : Frame → ℕ) {p : Play 1 r} (a : Point p) : Strategy q a B := by
  apply (exact_strategy q a).mpr
  have e : R B = PTO.b 2 := YNext.two.trans PTO.rank_calibration.2.symm
  exact (depth_le q a).trans ((typein_lt_type _ a.name).le.trans
    ((PTO.fixed_fair_lt 1 r).le.trans_eq e.symm))

theorem B_two : R B < two 1 := small_window.2.2.2.2

theorem B_gamma (r : ℕ) : R B < PTO.Fair.gamma 2 r := by
  induction r with
  | zero => exact B_two.trans (two_bounds 1).2.1
  | succ r ih => exact ih.trans ((typein_lt_type _ 0).trans (PTO.Fair.gamma_gap 2 r))

theorem no_third (q : Frame → ℕ) (r : ℕ) : ¬ Strategy q (Incoming.zero 1 r) B := by
  rw [exact_strategy,zero_depth]
  exact (B_gamma r).not_ge

theorem no_high (q : Frame → ℕ) (k : ℕ) : ¬ Strategy q (origin (k+1)) B := by
  rw [exact_strategy,exact_two q (origin (k+1)) (exists_two (game (k+1))).choose_spec]
  exact (B_two.trans_le (two_strict.monotone (by omega : 1 ≤ k+1))).not_ge

#print axioms Receipt.path
#print axioms Receipt.local_drop
#print axioms cost
#print axioms fund
#print axioms exact_strategy
#print axioms all_one
#print axioms no_third
#print axioms no_high
end
end WeakRelay.LinkFair.Refresh
