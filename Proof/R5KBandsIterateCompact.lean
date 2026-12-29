import R5KBandsIterateLadder

/-! 由同一条 J₁ 边控制整个可数档族。 -/
set_option autoImplicit false
noncomputable section
namespace R5KBandsIterate
open R5KLowerRestart R5KLowerRestart.FairRun OmegaY.PTO OmegaY.Keys R5KFullRoute Ordinal OneY.PairPTO
open R5KPriceRanks.Moving (C val)
open R5KLowerGap (J prices between)
variable {x : O} {k : ℕ} {p E t s : C}

abbrev lowCost (k : ℕ) (s : C) := fee (k+1) (axis 0 s)

def Low (k : ℕ) (t p E : C) := t ≤ p ∧ FairRun.route.Edge (val p) (val E) (lowCost k t)

theorem lowChange (g : X → X) (a : g (val s) = val s) :
    Route.act g (lowCost k s) = lowCost k s := by
  let v := fun _ : Fin 1 => s
  have e := natural v v g (fun _ => a) (k+1) (axisTerm 0 0)
  rw [axis_eq] at e; exact e

theorem lowDrop (k : ℕ) : CanDrop (Low k) := by
  intro t p E s z h l a
  have sp := l.trans_le h.1
  have ch : FairRun.route.Cheaper (lowCost k s) (lowCost k t) :=
    cheaper (.inr ⟨rfl,headKey_lt l _ _⟩)
  have e := h.2.lower fair (legal ((axis_fits _ _ _).mpr sp.le)) ch
  let L := [val p,val s,val z]
  have b : ∀ x ∈ L, x < val E := by
    simp only [L,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    exact ⟨h.2.lt,lt_trans (show val s < val p from sp) h.2.lt,lt_trans (show val z < val p from a) h.2.lt⟩
  obtain ⟨g,r⟩ := Route.batch fair h.2 L b [] (by simp) [(val p,lowCost k s)] (by
    intro y m; obtain rfl := List.mem_singleton.mp m; exact ⟨e,ch⟩)
  have v := r.below _ List.mem_cons_self
  let w : C := ⟨⟨g (val p),v.trans p.val.property⟩,lt_trans (show (⟨g (val p),_⟩ : D) < p.val from v) p.property⟩
  have high (y : C) (m : val y ∈ L) (d : y < p) : y < w :=
    (r.fixed _ m d).symm.trans_lt (r.mono _ m _ List.mem_cons_self d)
  have ms : val s ∈ L := by simp [L]
  refine ⟨w,v,⟨(high s ms sp).le,?_⟩,high z (by simp [L]) a⟩
  rw [← lowChange (k:=k) g (r.fixed _ ms sp)]
  exact r.terminal _ List.mem_cons_self

theorem Low.down (h : Low (k+1) t p E) : Low k p p E :=
  ⟨le_rfl,h.2.lower fair (legal ((axis_fits _ _ _).mpr le_rfl))
    (cheaper (.inl (Nat.lt_succ_self _)))⟩

theorem Low.fixed (o : OrderD) (h : Low 0 t p E) : omega0 ^ pos o p = pos o p := by
  have f := Price.rung_fits 0 0
  have l := Route.legal_roll (P:=FairRun.route) (x:=val p) (fun _ => val p) f (between 0).1
    (fun _ _ _ k => (Nat.not_lt_zero _ k).elim) (fun _ k => (Nat.not_lt_zero _ k).elim)
  rw [Route.roll_const f] at l
  obtain ⟨n,a⟩ := cheaper (j:=0) (i:=1) (t:=axis 0 t) (q:=axis 0 t) (.inl (by decide))
  have b : Edge 0 (val p) (val E) := h.2.lower fair l
    ⟨n,fun m d => (show J 0 ≤ fee 0 (axis 0 t) _ from above _ _ _).trans_lt (a m d)⟩
  rw [show pos o p = _ from R5KGraphCeiling.subrank o p]
  exact (R5KBandsAudit.common o (x:=p.val) (y:=E.val) b).2

theorem lift_zero_base (θ : O) : lift epsilonAbove θ = tower θ := by
  induction θ using WellFoundedLT.induction with
  | ind θ ih =>
    by_cases h : θ = 0
    · rw [h,lift,if_pos rfl,zero]
    funext z
    rw [lift.eq_def,if_neg h,pos_eq h]
    exact iSup_congr fun i => by rw [ih _ i.property]

theorem Low.bound (o : OrderD) (h : Low k p p E) (l : x < pos o p) : tier k x ≤ pos o p := by
  induction k generalizing p E x with
  | zero =>
    have e : diagonalStep epsilonAbove = cross := by
      funext y; rw [diagonalStep,lift_zero_base]; rfl
    change limit x ≤ pos o p
    rw [limit,← e]
    exact CanDrop.pulse_bound (lowDrop 0) o epsilonAbove (fun a _ b => epsilonAbove_le b (a.fixed o)) h l
  | succ k ih =>
    exact CanDrop.pulse_bound (lowDrop (k+1)) o (tier k) (fun a _ b => ih a.down b) h l

theorem simultaneous (o : OrderD) (h : Strong p E) (l : x < pos o p) :
    reach x ≤ pos o p ∧ ∀ k, Low k p p E := by
  have a (k : ℕ) : Low k p p E := ⟨le_rfl,h.lower fair
    (legal ((axis_fits _ _ _).mpr le_rfl)) ⟨0,fun _ _ => roof _ _ _⟩⟩
  exact ⟨Ordinal.iSup_le fun k => (a k).bound o l,a⟩

theorem compact_gap (o : OrderD) (n : ℕ) (h : x < endpoint o n) :
    reach x < endpoint o (n+1) := by
  letI := o
  obtain ⟨v,⟨p,m,e⟩,t⟩ := R5KGraphCeiling.atFloor o (n+1)
  have small : v < graph.a := (typein_lt_typein _).mp
    (t.trans_lt ((R5KGraphCeiling.below o _).trans_le (R5KGraphCeiling.upper o)))
  let a : C := ⟨p,m.trans small⟩
  let b : C := ⟨v,small⟩
  obtain ⟨y,u,w⟩ := graph.reflect n e (between _).1 (prices (by omega))
  have low : endpoint o n ≤ pos o a := (R5KGraphCeiling.floor_le (o:=o) (v:=p)
    ⟨⟨y,u.trans p.property⟩,u,w⟩).trans_eq (R5KGraphCeiling.subrank o a).symm
  have c : Strong a b := R5KFairCompile.lower e (by omega)
  exact (simultaneous o c (h.trans_le low)).1.trans_lt
    ((R5KGraphCeiling.subrank o a).trans_lt (((typein_lt_typein _).mpr m).trans_eq t))

theorem at_threshold (o : OrderD) (h : x < threshold o) : reach x < threshold o := by
  obtain ⟨n,b⟩ := Ordinal.lt_iSup_iff.mp h
  exact (compact_gap o n b).trans (R5KGraphCeiling.below o _)

theorem at_cut (o : OrderD) (h : x < cutRank o) : reach x < cutRank o := by
  obtain ⟨y,rfl⟩ := name o h
  obtain ⟨p,E,e,w⟩ := supply 1 [y]
  exact (simultaneous o e (inc o (w y List.mem_cons_self))).1.trans_lt (under o p)


/- 已经同时控制的整个低档族，现作为高档族的共同零层。 -/
def high (k : ℕ) : O → O := Nat.rec (pulse reach) (fun _ f => pulse f) k

def cap (x : O) := ⨆ k : ℕ, high k x

theorem Anchor.bound (o : OrderD) (h : Anchor k p p E) (l : x < pos o p) :
    high k x ≤ pos o p := by
  induction k generalizing p E x with
  | zero =>
    have d : CanDrop (Anchor 0) := fun h => h.drop
    exact d.pulse_bound o reach (fun a _ b => (simultaneous o (Root.strong a) b).1) h l
  | succ k ih =>
    have base : ∀ {u v w : C}, Anchor (k+1) u v w → ∀ y < pos o v, high k y ≤ pos o v :=
      fun b _ a => ih b.down a
    have d : CanDrop (Anchor (k+1)) := fun h => h.drop
    exact d.pulse_bound o _ base h l

theorem anchor (e : Edge (5+2*k) (val p) (val E)) : Anchor k p p E := by
  refine ⟨le_rfl,e.lower fair (R5KPriceRanks.Moving.legal ((axis_fits _ _ _).mpr le_rfl)) ⟨0,fun _ _ => ?_⟩⟩
  rw [show 5+2*k = 1+2*(k+1)+2 by omega]
  exact R5KPriceRanks.Moving.roof _ _ _

theorem high_gap (o : OrderD) (k n : ℕ) (l : x < endpoint o n) :
    high k x < endpoint o (n+5+2*k) := by
  letI := o
  obtain ⟨v,⟨p,m,e⟩,t⟩ := R5KGraphCeiling.atFloor o (n+5+2*k)
  have small : v < graph.a := (typein_lt_typein _).mp
    (t.trans_lt ((R5KGraphCeiling.below o _).trans_le (R5KGraphCeiling.upper o)))
  let a : C := ⟨p,m.trans small⟩
  let b : C := ⟨v,small⟩
  obtain ⟨y,u,w⟩ := graph.reflect n e (R5KLowerGap.between _).1 (R5KLowerGap.prices (by omega))
  have low : endpoint o n ≤ pos o a := (R5KGraphCeiling.floor_le (o:=o) (v:=p)
    ⟨⟨y,u.trans p.property⟩,u,w⟩).trans_eq (R5KGraphCeiling.subrank o a).symm
  have c : Anchor k a a b := anchor (R5KFairCompile.lower e (by omega))
  exact (c.bound o (l.trans_le low)).trans_lt
    ((R5KGraphCeiling.subrank o a).trans_lt (((typein_lt_typein _).mpr m).trans_eq t))

theorem cap_le (o : OrderD) (l : x < threshold o) : cap x ≤ threshold o := by
  obtain ⟨n,b⟩ := Ordinal.lt_iSup_iff.mp l
  exact Ordinal.iSup_le fun k => ((high_gap o k n b).trans (R5KGraphCeiling.below o _)).le

theorem pulse_lt {f : O → O} (g : ∀ y, y < f y) (x : O) : f x < pulse f x := by
  apply lt_of_le_of_lt (first_le f x x)
  exact Ordinal.lt_iSup_iff.mpr ⟨2,(g _).trans_le (first_le _ _ _)⟩

theorem reach_lt (x : O) : reach x < high 0 x :=
  pulse_lt (fun _ => (tier_grows 0 _).trans (bigger _ _)) x

theorem high_lt (k : ℕ) (x : O) : high k x < cap x := by
  have g (j : ℕ) (y : O) : y < high j y := by
    induction j generalizing y with
    | zero => exact ((tier_grows 0 _).trans (bigger _ _)).trans (reach_lt _)
    | succ j ih => exact (ih y).trans (pulse_lt ih y)
  exact Ordinal.lt_iSup_iff.mpr ⟨k+1,pulse_lt (g k) x⟩

theorem cap_cut (o : OrderD) (h : x < cutRank o) : cap x ≤ cutRank o := by
  obtain ⟨y,rfl⟩ := name o h
  apply Ordinal.iSup_le
  intro k
  obtain ⟨p,E,e,w⟩ := supply (5+2*k) [y]
  exact ((anchor e).bound o (inc o (w y List.mem_cons_self))).trans (under o p).le

theorem cap_handles {Q : Gap.Declared.Order} (h : Q.otp ≤ cap omegaType) :
    Handles Q ∧ (OrderD → Hosted Q) := by
  have a (o : OrderD) := (h.trans (cap_le o ((R5KGraphCeiling.first o).trans
    (R5KGraphCeiling.below o _)))).trans_lt (R5KGraphCeiling.strict o)
  exact ⟨R5KPriceRanks.handles_iff.mpr fun o => ((a o).trans (mass_lt o)).le,fun o => hosted o (a o)⟩
end R5KBandsIterate
