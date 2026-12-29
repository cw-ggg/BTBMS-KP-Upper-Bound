import OrdinalBridge.Upstream
import OneYTruth.OmegaPTO
import GapBridge.TowerBounds

/-!
# The first returned point of the one-band Fair order

`two k` lies between successive physical weak-magma ω-Y seed ranks and is
minimal among all placements of a diagonal edge into the distinguished left
endpoint. The key arity alone controls the level of iterated epsilon closure.
The final comparison with the original iBLP `J` is a cofinality criterion.
-/

set_option autoImplicit false
namespace OrdinalBridge.FairSeed
open OmegaY.PTO OmegaY.Keys OneY.PairPTO Ordinal
open OmegaY.PTO.Gap.Original (nextLimit)
open IBLP.WF030 IBLP.Shift
open scoped Ordinal

noncomputable section

variable {k : ℕ}

def two (k : ℕ) := typein (Fair.Lt (k+1) 0) 2

private theorem axis_lt_high {X : Type} [LinearOrder X] (k : ℕ) (x : X) :
    axis k x < high (k+1) X :=
  ⟨0,fun j l => (Fin.not_lt_zero j l).elim,by simp [axis,headKey,high]⟩

theorem first_move (K r : ℕ) :
    Fair.event K r 0 = ⟨0, high K ℕ, 0, 1, (Fair.run K r 0).pulse⟩ := by
  have bad : ¬ (Fair.atTime K r 0).Held 0 (Fair.unpack K 0) 0 0 := by
    intro h
    exact (lt_irrefl _) ((Fair.atTime K r 0).good.valid h.2.2.2).2.2.1
  change Fair.choose (Fair.run K r 0) ⟨0,0,0,0⟩ = _
  exact dif_neg bad

theorem first_edge (k r : ℕ) :
    (Fair.atTime (k+1) r 1).Held 0 (axis k 2) 2 0 := by
  rw [Fair.next, first_move]
  let s := (⟨0, high (k+1) ℕ, 0, 1, (Fair.run (k+1) r 0).pulse⟩ :
    (Fair.atTime (k+1) r 0).Move).result
  have a : 2 < s.n := by change 2 < 3; decide
  have b : 0 < s.n := by change 0 < 3; decide
  have e : mapKey s.pos (axis k 2) = axis k 0 := by
    funext i
    cases i using Fin.cases <;> simp [mapKey,axis,headKey,high]
    rfl
  refine ⟨a,b,?_,?_⟩
  · intro i z h
    cases i using Fin.cases <;> simp [axis,headKey,high] at h
    have hz : 2 = z := WithTop.coe_eq_coe.mp h
    exact hz ▸ a
  · change s.A 0 (mapKey s.pos (axis k 2)) (s.pos 2) (s.pos 0)
    rw [e]
    have t : Fair.seed (k+1) (r+1) 0 (axis k 0) 0 1 :=
      ⟨Nat.succ_pos _,(axis_fits _ _ _).mpr le_rfl,rfl,rfl⟩
    exact ⟨t.2.1,_,.endpoint t (.inr ⟨rfl,axis_lt_high k 0⟩),le_rfl⟩

section Bands
variable {X : Type} [LinearOrder X] {W : Bands (k+1) 1 X} {x y : X}

private theorem points {q : Key (k+1) X} (c : W.R 0 q x y) (r : ℕ) :
    ∃ h : Fin r → X, StrictMono h ∧ ∀ i, h i < x := by
  induction r with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨h,hs,hx⟩ := ih
    let f := Fin.append h (fun _ : Fin 1 => x)
    let a : Fin (n+1) := Fin.natAdd n 0
    have e : f a = x := Fin.append_right _ _ _
    have fs : StrictMono f := append_strict hs
      (fun i j l => (l.ne (Subsingleton.elim i j)).elim) (fun i _ => hx i)
    have bd (i) : f i < y := by
      cases i using Fin.addCases <;> simp only [f,Fin.append_left,Fin.append_right]
      · exact (hx _).trans (W.valid c).2.2
      · exact (W.valid c).2.2
    obtain ⟨g,gs,gb,_⟩ := W.reflect f a fs bd (show W.R 0 q (f a) y by rw [e]; exact c)
    exact ⟨g,gs,fun i => (gb i).trans_eq e⟩

/-- Freeze an arbitrary finite prefix below the control point and reset both
endpoints of the resulting band model to the edge under consideration. -/
theorem diagonal_seed [WellFoundedLT X] [Countable X] {q : Key (k+1) X}
    (c : W.R 0 q x y) (h₀ : q 0 = ↑x)
    (hp : x < W.p) (ye : y ≤ W.E) : b (k+1) ≤ typein ((· < ·) : X → X → Prop) x := by
  rw [← Final.scale_eq seven]
  apply (scale_lub k).2
  rintro _ ⟨r,rfl⟩
  obtain ⟨h,hs,hx⟩ := points c (r+2)
  have hp' (i) := (hx i).trans hp
  have he (i) := (hp' i).trans W.lt
  let Y := Interval h W.E
  let seg : Prefix.Segment W h (fun z : Y => z.val) :=
    ⟨hs,fun _ _ a => a,fun i z => z.property.1 i,
      ⟨W.p,hp',W.lt.le⟩,⟨W.E,he,le_rfl⟩,rfl,rfl,
      fun z g l => ⟨⟨z,g,l.le⟩,rfl⟩,fun z => z.property.2⟩
  have xy := (W.valid c).2.2
  let a : Y := ⟨x,hx,(hp.trans W.lt).le⟩
  let d : Y := ⟨y,fun i => (hx i).trans xy,ye⟩
  have init (j) (l : j < r+2) : seg.instanceOf.R j (high k Y) a d := by
    refine ⟨l,high_fits _,W.weaken c (seg.shape _ (high_fits _)) ?_⟩
    apply le_of_lt
    refine ⟨0,fun i p => (Fin.not_lt_zero i p).elim,?_⟩
    simpa [headKey,h₀] using hx ⟨j,l⟩
  let V : Bands k (r+2) Y := { seg.instanceOf with p := a, E := d, lt := xy, initial := init }
  have l : mu k (r+1) < typein ((· < ·) : Y → Y → Prop) a := V.smaller
  apply le_trans l.le
  apply type_le_iff'.mpr
  exact ⟨⟨⟨fun z => ⟨z.val.val,z.property⟩, fun _ _ e =>
    Subtype.ext (Subtype.ext (congrArg (fun w : {u : X // u < x} => w.val) e))⟩,Iff.rfl⟩⟩

/-- A diagonal key with `j` copies of the cut, then only top entries. -/
def diag (k j : ℕ) (x : X) : Key (k+1) X :=
  toLex fun i => if i.val < j then ↑x else ⊤

omit [LinearOrder X] in
private theorem diag_one (k : ℕ) (x : X) : diag k 1 x = axis k x := by
  funext i
  cases i using Fin.cases <;> simp [diag,axis,headKey,high]

omit [LinearOrder X] in
private theorem diag_zero (k : ℕ) (x : X) : diag k 0 x = high (k+1) X := by
  funext i
  simp [diag,high]

private theorem diag_fits (k j : ℕ) (x : X) : Fits (diag k j x) x := by
  constructor
  · intro a b ab
    simp only [diag,Pi.toLex_apply]
    split_ifs <;> first | exact le_rfl | exact le_top | omega
  · intro i y e
    simp only [diag,Pi.toLex_apply] at e
    split at e
    · exact (WithTop.coe_eq_coe.mp e).ge
    · simp at e

private theorem diag_lt {j : ℕ} (hj : j ≤ k) (x : X) :
    diag k (j+1) x < diag k j x := by
  refine ⟨⟨j,Nat.lt_succ_of_le hj⟩,?_,?_⟩
  · intro a l
    change a.val < j at l
    simp [diag,l,l.le]
  · simp [diag]

omit [LinearOrder X] in
private theorem diag_eval (k j : ℕ) (f : Fin 2 → X) :
    eval (fun i : Fin (k+1) => if i.val < j then some 1 else none) f = diag k j (f 1) := by
  funext i
  simp only [eval,diag,Pi.toLex_apply]
  split_ifs <;> rfl

private theorem returns {q : Key (k+1) X} (c : W.R 0 q x y) {h : X} (hx : h < x) :
    ∃ z, h < z ∧ z < x ∧ ∀ j, diag k j x < q → W.R 0 (diag k j z) z x := by
  let f := Fin.append (fun _ : Fin 1 => h) (fun _ : Fin 1 => x)
  have fs : StrictMono f := append_strict
    (fun i j l => (l.ne (Subsingleton.elim i j)).elim)
    (fun i j l => (l.ne (Subsingleton.elim i j)).elim) (fun _ _ => hx)
  have bd (i) : f i < y := by
    cases i using Fin.addCases <;> simp only [f,Fin.append_left,Fin.append_right]
    · exact hx.trans (W.valid c).2.2
    · exact (W.valid c).2.2
  obtain ⟨g,gs,gb,fix,_,e⟩ := W.reflect f 1 fs bd c
  have l : (0 : Fin (1+1)) < 1 := by decide
  refine ⟨g 1,(fix _ l).symm.trans_lt (gs l),gb 1,?_⟩
  intro j t
  have a := e 0 (fun i => if i.val < j then some 1 else none) 1
  rw [diag_eval,diag_eval] at a
  exact a (.inr ⟨rfl,t⟩) (W.weaken c (diag_fits k j x) t.le)

variable [WellFoundedLT X]

local notation "rk" => typein ((· < ·) : X → X → Prop)

theorem diagonal_fixed {q : Key (k+1) X} (c : W.R 0 q x y) (h₀ : q 0 = ↑x) :
    ω ^ rk x = rk x := by
  obtain ⟨h,hx,_⟩ := W.reduce c
  have pos : 0 < rk x := lt_of_le_of_lt bot_le ((typein_lt_typein _).mpr hx)
  have lim : Order.IsSuccLimit (rk x) := by
    rw [Ordinal.isSuccLimit_iff, Order.isSuccPrelimit_iff_succ_lt]
    refine ⟨pos.ne',?_⟩
    intro a l
    obtain ⟨t,rfl⟩ := typein_surj _ (l.trans (typein_lt_type _ _))
    obtain ⟨z,tz,zx,_⟩ := returns c ((typein_lt_typein _).mp l)
    exact (Order.succ_le_iff.mpr ((typein_lt_typein _).mpr tz)).trans_lt
      ((typein_lt_typein _).mpr zx)
  refine le_antisymm ((opow_le_of_isSuccLimit omega0_ne_zero lim).mpr ?_)
    (isNormal_opow one_lt_omega0).strictMono.le_apply
  intro a l
  obtain ⟨t,rfl⟩ := typein_surj _ (l.trans (typein_lt_type _ _))
  have tx : t < x := (typein_lt_typein _).mp l
  have sm : axis k t < q := by
    refine ⟨0,fun i p => (Fin.not_lt_zero i p).elim,?_⟩
    simpa [axis,headKey,h₀] using tx
  have u := W.weaken c ((axis_fits _ _ _).mpr tx.le) sm.le
  exact le_trans le_add_self (W.project.room u hx)

/-- At each successor level close under all finite iterations of the last operation. -/
def jump : ℕ → Ordinal.{0} → Ordinal.{0}
  | 0 => epsilonAbove
  | n+1 => fun a => ⨆ m : ℕ, (jump n)^[m] a

theorem jump_one : jump 1 = nextLimit := rfl

theorem jump_lt (n : ℕ) (a : Ordinal.{0}) : a < jump n a := by
  induction n with
  | zero => exact epsilonAbove_lt _
  | succ n ih => exact Ordinal.lt_iSup_iff.mpr ⟨1,ih⟩

theorem jump_strict (n : ℕ) (a : Ordinal.{0}) : jump n a < jump (n+1) a :=
  Ordinal.lt_iSup_iff.mpr ⟨2,jump_lt _ _⟩

theorem diagonal_jump {j n : ℕ} (jn : j+n = k+1) (c : W.R 0 (diag k j x) x y)
    {a : Ordinal.{0}} (ax : a < rk x) : jump n a ≤ rk x := by
  induction n generalizing j x y a with
  | zero =>
    have p : 0 < j := by omega
    exact epsilonAbove_le ax (diagonal_fixed c (by simp [diag,p]))
  | succ n ih =>
    apply Ordinal.iSup_le_iff.mpr
    intro m
    suffices (jump n)^[m] a < rk x from this.le
    induction m with
    | zero => exact ax
    | succ m hm =>
      rw [Function.iterate_succ_apply']
      obtain ⟨t,et⟩ := typein_surj _ (hm.trans (typein_lt_type _ _))
      have tx := (typein_lt_typein _).mp (et.trans_lt hm)
      obtain ⟨z,tz,zx,f⟩ := returns c tx
      exact (ih (j:=j+1) (by omega) (f _ (diag_lt (by omega) _))
        (et.symm.trans_lt ((typein_lt_typein _).mpr tz))).trans_lt
          ((typein_lt_typein _).mpr zx)

end Bands

section Named
variable {X : Type} [LinearOrder X] (d : Fair.Naming (k+1) 0 X)

private theorem named_edge : d.witness.R 0 (axis k (d.name.symm 2))
    (d.name.symm 2) d.witness.p := by
  have e : mapKey d.name (axis k (d.name.symm 2)) = axis k 2 := by
    funext i
    cases i using Fin.cases <;> simp [mapKey,axis,headKey,high]
  refine ⟨1,?_⟩
  change (Fair.atTime (k+1) 0 1).Held 0 (mapKey d.name (axis k (d.name.symm 2)))
    (d.name (d.name.symm 2)) (d.name (d.name.symm 0))
  rw [e,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact first_edge k 0

variable [WellFoundedLT X] [Countable X]
local notation "rk" => typein ((· < ·) : X → X → Prop)

private theorem named_bounds :
    b (k+1) ≤ rk (d.name.symm 2) ∧ rk (d.name.symm 2) < rk d.witness.p ∧
    ω ^ rk (d.name.symm 2) = rk (d.name.symm 2) ∧
    (0 < k → b (k+1) < rk (d.name.symm 2)) ∧
    (∀ a, a < rk (d.name.symm 2) → jump k a ≤ rk (d.name.symm 2)) ∧
    (∀ a, a < rk d.witness.p → jump (k+1) a ≤ rk d.witness.p) := by
  have e := named_edge d
  have l := (d.witness.valid e).2.2
  have c := e
  rw [← diag_one] at c
  refine ⟨diagonal_seed e (by simp [axis,headKey]) l d.witness.lt.le,
    (typein_lt_typein _).mpr l, d.witness.project.fixed e, ?_,
    fun _ h => diagonal_jump (by omega) c h, ?_⟩
  · intro p
    obtain ⟨h,hx,_⟩ := d.witness.reduce c
    obtain ⟨z,_,zx,f⟩ := returns c hx
    have g := f _ (diag_lt (show 1 ≤ k from p) _)
    exact (diagonal_seed g (by simp [diag]) (zx.trans l) (l.trans d.witness.lt).le).trans_lt
      ((typein_lt_typein _).mpr zx)
  · intro a ha
    have q := d.witness.initial 0 (Nat.zero_lt_succ _)
    rw [← diag_zero k d.witness.p] at q
    exact diagonal_jump (by omega) q ha
end Named

/-- A single frozen schedule, with `r = 0`. Only the arity varies. -/
theorem two_bounds (k : ℕ) :
    b (k+1) ≤ two k ∧ two k < Fair.gamma (k+1) 0 ∧
    ω ^ two k = two k ∧
    (0 < k → b (k+1) < two k) ∧
    (∀ a, a < two k → jump k a ≤ two k) ∧
    (∀ a, a < Fair.gamma (k+1) 0 → jump (k+1) a ≤ Fair.gamma (k+1) 0) := by
  let o := IsWellOrder.linearOrder (Fair.Lt (k+1) 0)
  let d : @Fair.Naming (k+1) 0 ℕ o := ⟨Equiv.refl _,fun _ _ => Iff.rfl⟩
  exact @named_bounds k ℕ o d ⟨Fair.wellFounded _ _⟩ inferInstance

theorem mu_window (k : ℕ) :
    Fair.gamma (k+1) 0 < mu (k+1) 1 ∧ mu (k+1) 1 < b (k+2) := by
  rw [← Fair.type_eq_mu (k+1) 0]
  exact ⟨typein_lt_type _ _,fixed_fair_lt _ _⟩

theorem seed_window (k : ℕ) : b (k+1) ≤ two k ∧ two k < Fair.gamma (k+1) 0 ∧
    Fair.gamma (k+1) 0 < b (k+2) :=
  ⟨(two_bounds k).1,(two_bounds k).2.1,(mu_window k).1.trans (mu_window k).2⟩

theorem jump_mono (a : Ordinal.{0}) : StrictMono (fun n => jump n a) :=
  strictMono_nat_of_lt_succ (fun n => jump_strict n a)

theorem limit_window (k : ℕ) :
    nextLimit (b (k+1)) ≤ Fair.gamma (k+1) 0 ∧ Fair.gamma (k+1) 0 < mu (k+1) 1 ∧
      mu (k+1) 1 < b (k+2) := by
  obtain ⟨l,u,_,_,_,g⟩ := two_bounds k
  exact ⟨((jump_mono _).monotone (Nat.succ_pos k)).trans (g _ (l.trans_lt u)),mu_window k⟩

theorem strong_window (k : ℕ) (p : 0 < k) :
    b (k+1) < jump k (b (k+1)) ∧ jump k (b (k+1)) ≤ two k ∧
    two k < jump (k+1) (two k) ∧ jump (k+1) (two k) ≤ Fair.gamma (k+1) 0 := by
  obtain ⟨_,u,_,l,t,g⟩ := two_bounds k
  exact ⟨jump_lt _ _,t _ (l p),jump_lt _ _,g _ u⟩

/-- The measured iBLP peak above `02` already lies at or before name 2
of the single-band binary-key order. -/
theorem code02_le_two : R code02 ≤ two 1 := by
  rw [peak_02,YNext.two,← rank_calibration.2]
  exact (strong_window 1 (by decide)).2.1

theorem F_lt_two (m : ℕ) : R (F m) < two (m+1) := by
  apply lt_of_lt_of_le _ (seed_window (m+1)).1
  rcases Nat.eq_zero_or_pos m with rfl|p
  · rw [YNext.Calibration.adjacent 0 (by decide)]
    exact b_strict (by decide)
  · exact YNext.Omega.F_strict m p

/-- The two calibrated iBLP seeds bracket the unary one-band points. -/
theorem small_window : R (F 0) ≤ two 0 ∧ two 0 < Fair.gamma 1 0 ∧
    R (peak (F 0)) ≤ Fair.gamma 1 0 ∧ Fair.gamma 1 0 < R (F 1) ∧ R (F 1) < two 1 := by
  rw [peak_seed,YNext.Calibration.adjacent 0 (by decide),YNext.Calibration.adjacent 1 le_rfl]
  obtain ⟨l,h,u⟩ := seed_window 0
  exact ⟨l,h,(limit_window 0).1,u,(two_bounds 1).2.2.2.1 (by decide)⟩

/-- An unconditional margin above each iBLP peak. -/
theorem peak_lt_two (m : ℕ) : R (peak (F m)) < two (m+1) := by
  rcases Nat.eq_zero_or_pos m with rfl|p
  · obtain ⟨_,_,l,h,u⟩ := small_window
    exact l.trans_lt (h.trans u)
  rw [peak_seed]
  obtain ⟨_,_,_,_,t,_⟩ := two_bounds (m+1)
  exact ((jump_mono _) (show 1 < m+1 by omega)).trans_le (t _ (F_lt_two _))

theorem two_strict : StrictMono two := by
  apply strictMono_nat_of_lt_succ
  intro k
  obtain ⟨_,h,l⟩ := seed_window k
  exact (h.trans l).trans_le (seed_window (k+1)).1

theorem two_sup : omegaType = ⨆ k, two k := by
  rw [omegaType_eq]
  apply le_antisymm
  · exact Ordinal.iSup_le_iff.mpr fun k => (seed_window k).1.trans
      (le_ciSup bddAbove_of_small k)
  · refine Ordinal.iSup_le_iff.mpr fun k => ?_
    obtain ⟨_,h,l⟩ := seed_window k
    exact (h.trans l).le.trans (le_ciSup bddAbove_of_small (k+1))

theorem two_lt_omega (k : ℕ) : two k < omegaType := by
  rw [two_sup]
  exact Ordinal.lt_iSup_iff.mpr ⟨k+1,two_strict (Nat.lt_succ_self k)⟩

theorem omega_eq_iff : omegaType = R J ↔ ∀ k, ∃ m, two k < R (F m) := by
  constructor
  · intro e k
    exact (Upstream.lt_J_iff _).mp ((two_lt_omega k).trans_eq e)
  intro h
  refine le_antisymm ?_ YNext.Omega.J_upper
  rw [two_sup]
  exact Ordinal.iSup_le_iff.mpr fun k => ((Upstream.lt_J_iff _).mpr (h k)).le

/-- If `J` falls short, a single initial segment captures the whole family. -/
theorem J_lt_omega_iff : R J < omegaType ↔ ∃ k, ∀ m, R (F m) < two k := by
  constructor
  · rw [two_sup,Ordinal.lt_iSup_iff]
    rintro ⟨k,h⟩
    exact ⟨k,fun m => (Upstream.F_lt_J m).trans h⟩
  rintro ⟨k,h⟩
  rw [J_sup]
  exact (Ordinal.iSup_le_iff.mpr fun m => (h (m+2)).le).trans_lt (two_lt_omega k)

/-- Every candidate that reaches a given initial segment must use at least
its index. The endpoint case is included. -/
theorem witness_index {m : ℕ} (l : two k ≤ R (F m)) : k ≤ m := by
  by_contra! h
  exact (F_lt_two m).not_ge ((two_strict.monotone h).trans l)

section Minimal
variable {X : Type} [LinearOrder X] {W : Bands (k+1) 1 X} {x : X}

/-- An eligible strict predecessor of the all-top key at physical position zero
must start with zero. This is the only extra constraint at the first firing. -/
private theorem mapped_axis {q : Key (k+1) ℕ} (fit : Fits q 0)
    (l : q < high (k+1) ℕ) (f : ℕ → X) : mapKey f q ≤ axis k (f 0) := by
  have e : q 0 = ↑(0 : ℕ) := by
    cases h : q 0 with
    | top =>
      exfalso
      apply l.ne
      funext i
      exact top_unique (h ▸ fit.1 (Fin.zero_le i))
    | coe z => exact WithTop.coe_eq_coe.mpr (Nat.eq_zero_of_le_zero (fit.2 _ _ h))
  apply Pi.toLex_monotone
  intro i
  cases i using Fin.cases <;> simp [e,high]

private theorem first_read (c : W.R 0 (axis k x) x W.p) :
    ∃ f : ℕ → X, Fair.Reads W (Fair.atTime (k+1) 0 1).n (Fair.atTime (k+1) 0 1).A f ∧
      f ((Fair.atTime (k+1) 0 1).pos 2) = x := by
  rw [Fair.next,first_move]
  let f (i : ℕ) := if i = 0 then x else if i = 1 then W.p else W.E
  have u := (W.valid c).2.2
  have inc : Fair.Inc 3 f := by
    intro i j h b
    unfold f
    split_ifs <;> first | exact u | exact u.trans W.lt | exact W.lt | omega
  refine ⟨f,⟨inc,?_⟩,rfl⟩
  change ∀ ⦃i q a b⦄, Fair.fire (Fair.seed (k+1) 1) 0 (high (k+1) ℕ) 0 1 i q a b → _
  rintro i q a b ⟨fit,t,h,l⟩
  cases h with
  | retain e =>
    obtain ⟨ir,_,rfl,rfl⟩ := e
    exact W.start ir (inc.fits fit (show old 0 1 0 < 3 by decide))
  | internal e y =>
    obtain ⟨_,_,_,rfl⟩ := e
    exact (lt_irrefl _ y).elim
  | endpoint e z =>
    obtain ⟨_,_,rfl,_⟩ := e
    rcases z with z | ⟨rfl,z⟩
    · omega
    exact W.weaken c (inc.fits fit (by decide)) (mapped_axis fit (l.trans_lt z) f)

private theorem initial_read {f : ℕ → X}
    (a : Fair.Reads W (Fair.atTime (k+1) 0 1).n (Fair.atTime (k+1) 0 1).A f) :
    let d := Fair.event (k+1) 0 0
    Fair.Reads W (Fair.atTime (k+1) 0 0).n (Fair.atTime (k+1) 0 0).A (f ∘ old d.c d.u) := by
  let d := Fair.event (k+1) 0 0
  let s := Fair.atTime (k+1) 0 0
  constructor
  · intro i j ij jn
    apply a.inc (old_strict d.c d.u ij)
    change old d.c d.u j < s.n+(d.u-d.c)
    change j < s.n at jn
    unfold old
    split <;> omega
  · intro i q u v e
    have eq : mapKey (f ∘ old d.c d.u) q = mapKey f (mapKey (old d.c d.u) q) := by
      funext j
      cases h : q j <;> simp [mapKey,h]
    rw [eq]
    exact a.facts (s.good.preserve e)

/-- Start the coherent Fair embedding with an explicitly prescribed name 2. -/
theorem family_at (c : W.R 0 (axis k x) x W.p) :
    ∃ d : Fair.Family W, d.value 2 = x := by
  let s := Fair.atTime (k+1) 0
  let d := Fair.event (k+1) 0
  let S := fun m => {f : ℕ → X // Fair.Reads W (s m).n (s m).A f}
  obtain ⟨f,a,e⟩ := first_read c
  have move (m : ℕ) (t : S m) :
      ∃ u : S (m+1), ∀ i, u.val (old (d m).c (d m).u i) = t.val i := by
    obtain ⟨g,v,h⟩ := t.property.advance (s m).good (d m).ok.2.2.2
    exact ⟨⟨g,v⟩,h⟩
  let g : ∀ m, S (m+1) := Nat.rec (motive := fun m => S (m+1)) ⟨f,a⟩
    (fun m t => (move (m+1) t).choose)
  let out : ∀ m, S m := fun m => match m with
    | 0 => ⟨_,initial_read a⟩
    | n+1 => g n
  have coh (m i : ℕ) : (out (m+1)).val (old (d m).c (d m).u i) = (out m).val i := by
    cases m with
    | zero => rfl
    | succ m => exact (move (m+1) (g m)).choose_spec i
  let D : Fair.Family W := ⟨fun m => (out m).val,fun m => (out m).property,coh⟩
  exact ⟨D,(D.agrees (first_edge k 0).1).trans e⟩

variable [WellFoundedLT X]

theorem two_minimal (c : W.R 0 (axis k x) x W.p) :
    two k ≤ typein ((· < ·) : X → X → Prop) x := by
  obtain ⟨d,rfl⟩ := family_at c
  have le (i : ℕ) : typein (Fair.Lt (k+1) 0) i ≤ typein ((· < ·) : X → X → Prop) (d.value i) := by
    induction i using (Fair.wellFounded (k+1) 0).induction with
    | h i ih =>
      apply le_of_forall_lt
      intro β l
      obtain ⟨j,rfl⟩ := typein_surj _ (l.trans (typein_lt_type _ _))
      have ji := (typein_lt_typein _).mp l
      exact (ih j ji).trans_lt ((typein_lt_typein _).mpr (d.inc ji))
  exact le 2
end Minimal

/-- Ranks at which the first returned diagonal can be placed in any one-band model. -/
def returnRanks (k : ℕ) : Set Ordinal.{0} :=
  {a | ∃ (X : Type) (_ : LinearOrder X) (_ : WellFoundedLT X) (W : Bands (k+1) 1 X) (x : X),
    W.R 0 (axis k x) x W.p ∧ typein ((· < ·) : X → X → Prop) x = a}

theorem two_isLeast (k : ℕ) : IsLeast (returnRanks k) (two k) := by
  constructor
  · let o := IsWellOrder.linearOrder (Fair.Lt (k+1) 0)
    let d : @Fair.Naming (k+1) 0 ℕ o := ⟨Equiv.refl _,fun _ _ => Iff.rfl⟩
    exact ⟨ℕ,o,⟨Fair.wellFounded _ _⟩,d.witness,2,named_edge d,rfl⟩
  · rintro _ ⟨X,o,w,W,x,c,rfl⟩
    exact two_minimal c

/-- Only the rank of the returned diagonal must be below an iBLP point.
The model itself, including its distinguished pair, can extend beyond that point. -/
theorem omega_eq_iff_models : omegaType = R J ↔
    ∀ k, ∃ m a, a ∈ returnRanks k ∧ a < R (F m) := by
  rw [omega_eq_iff]
  constructor
  · intro h k
    obtain ⟨m,l⟩ := h k
    exact ⟨m,two k,(two_isLeast k).1,l⟩
  intro h k
  obtain ⟨m,a,c,l⟩ := h k
  exact ⟨m,((two_isLeast k).2 c).trans_lt l⟩
end

#print axioms first_move
#print axioms first_edge
#print axioms diagonal_seed
#print axioms diagonal_fixed
#print axioms jump_one
#print axioms jump_lt
#print axioms jump_strict
#print axioms diagonal_jump
#print axioms two_bounds
#print axioms mu_window
#print axioms seed_window
#print axioms jump_mono
#print axioms limit_window
#print axioms strong_window
#print axioms code02_le_two
#print axioms F_lt_two
#print axioms small_window
#print axioms peak_lt_two
#print axioms two_strict
#print axioms two_sup
#print axioms two_lt_omega
#print axioms omega_eq_iff
#print axioms J_lt_omega_iff
#print axioms witness_index
#print axioms family_at
#print axioms two_minimal
#print axioms two_isLeast
#print axioms omega_eq_iff_models
end OrdinalBridge.FairSeed
