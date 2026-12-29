import OrdinalBridge.High.Level

/-! Actual iBLP controls and their ranks. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO TBMS.PTO
open scoped Ordinal
open Beyond (Brick Valid Bounded Starts floor)
noncomputable section
variable {V : Diagram} {B : Brick} {F : Seed} {a : Ordinal.{0}}

def plus (B : Brick) := build double B [[]]

theorem plus_eq (B : Brick) (V : Diagram) : V ++ (plus B).part V =
    V ++ B.part V ++ double.rows (V.length+1) (V ++ B.part V).length := by
  change V ++ parts double B V ([] ++ [[]]) = _
  rw [lastPack,pack,List.map_nil,List.append_nil];rfl

theorem Regular.plus (r : Regular B F) : Regular (plus B) (bump F) := by
  constructor
  · intro V a v p h
    rw [plus_eq] at p ⊢
    rw [double_control r v p]
    change nfp (diag F) (R V+1) ≤ deriv (diag F) (a+1)
    rw [deriv_add_one]
    exact nfp_monotone (diag_normal F).monotone (Order.succ_le_succ h)
  intro V v p
  rw [plus_eq] at p ⊢
  rw [double_control r v p]
  change nfp (diag F) _ ∈ Set.range (deriv (diag F))
  rw [mem_range_deriv (diag_normal F)]
  exact nfp_fp (diag_normal F) _

def base := Beyond.asBrick []

def epsilon : Seed where
  fn := eps
  norm := isNormal_deriv _
  large a := ((isNormal_opow one_lt_omega0).monotone (isNormal_deriv _).strictMono.le_apply).trans_eq
    (deriv_fp (isNormal_opow one_lt_omega0) a)

theorem base_regular : Regular base epsilon := by
  constructor
  · intro V a v p h
    have t := Ladder.bounded 0 (a:=a) (V:=V)
    rw [Nat.cast_zero,zero_add,phi_one] at t
    exact t v p h
  intro V v p
  change R (V ++ Ladder.block V 0) ∈ Set.range eps
  rw [eps,mem_range_deriv (isNormal_opow one_lt_omega0)]
  have e := Ladder.block_fixed (m:=0) v p
  rw [Nat.cast_zero,phi,if_pos rfl] at e
  exact e

def bricks (n : ℕ) := plus^[n] base

def fn (n : ℕ) := bump^[n] epsilon

theorem bricks_regular (n : ℕ) : Regular (bricks n) (fn n) := by
  induction n with
  | zero => exact base_regular
  | succ n ih =>
    rw [bricks,fn,Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ih.plus

def rounds (V : Diagram) (n : ℕ) := series (floor V) (duo (V.length+1) (floor V).length) n

theorem floor_len (V : Diagram) : (floor V).length = V.length+1 := by simp [Beyond.floor,Beyond.block,Ladder.block]

theorem rounds_eq (v : 0 < V.length) (n : ℕ) : rounds V n = V ++ (bricks n).part V := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bricks,Function.iterate_succ_apply',plus_eq]
    change rounds V (n+1) = V ++ (bricks n).part V ++ double.rows _ (V ++ (bricks n).part V).length
    rw [←ih,rounds,series,tile]
    have h := floor_len V
    have t := double.move (c:=(floor V).length+1) (u:=(floor V).length) (by omega) le_rfl (V.length+1)
      (duo (V.length+1) (floor V).length).length n
    rw [slide,if_pos (by omega)] at t
    unfold rounds
    rw [series_len,show double.rows = duo from rfl]
    rw [show double.rows = duo from rfl] at t
    rw [t]

theorem rounds_rank (v : 0 < V.length) (n : ℕ) (p : Path IBLP.D (rounds V (n+1))) :
    R (rounds V (n+1)) = nfp (diag (fn n)) (R V+1) := by
  rw [rounds_eq v,bricks,Function.iterate_succ_apply',plus_eq] at p ⊢
  exact double_control (bricks_regular n) v p

def loop (V : Diagram) := latch (floor V) (duo (V.length+1) (floor V).length)

theorem loop_rank (v : 0 < V.length) (p : Path IBLP.D (loop V)) :
    R (loop V) = ⨆ n : ℕ, nfp (diag (fn (n+1))) (R V+1) := by
  rw [loop] at p ⊢
  rw [limit_latch p]
  apply iSup_congr
  intro n
  have t := p.next (n+2) ((sound030.ofPath p).always _)
  rw [full_latch p] at t
  exact rounds_rank v (n+1) t

theorem eps_le (a : Ordinal.{0}) : eps a ≤ (seed 1).fn a := by
  have h (a : Ordinal.{0}) : ω ^ (seed 1).fn a = (seed 1).fn a := enum_base powerSeed a
  induction a using Ordinal.limitRecOn with
  | zero =>
    rw [eps,deriv_zero_right]
    exact nfp_le_fp (isNormal_opow one_lt_omega0).monotone bot_le (h _).le
  | add_one a ih =>
    rw [eps,deriv_add_one]
    exact nfp_le_fp (isNormal_opow one_lt_omega0).monotone
      (Order.succ_le_iff.mpr (ih.trans_lt ((seed 1).norm.strictMono (Order.lt_succ _)))) (h _).le
  | limit a ha ih =>
    rw [eps,deriv_limit _ ha]
    exact Ordinal.iSup_le_iff.mpr fun i => (ih _ i.property).trans ((seed 1).norm.monotone (le_of_lt i.property))

theorem pay_fn {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
    {W : Static L ((· < ·) : X → X → Prop)} (I : Beyond.Levels L) (n : ℕ) : Pays W (I.i (2*(n+1))) (fn n) := by
  induction n with
  | zero =>
    intro x S a s e
    exact (pay_seed I 1 (x:=x) s e).down (eps_le _)
  | succ n ih =>
    rw [Nat.mul_succ,fn,Function.iterate_succ_apply']
    exact ih.bump (I.lt _) (I.lt _)

theorem fn_paid : Paid fn := fun I n => ⟨_,pay_fn I n⟩

theorem loop_lt (ha : a < type Before) : (⨆ n : ℕ, nfp (diag (fn (n+1))) (a+1)) < type Before := by
  have h := (delta_add (ha.trans_eq native_delta) (one_lt_omega0.trans Tower.omega_lt)).trans_eq native_delta.symm
  refine lt_of_le_of_lt (Ordinal.iSup_le_iff.mpr ?_) (uniform_lt fn_paid h)
  intro n
  refine le_trans ?_ (Ordinal.le_iSup (fun i => (fn i).fn (a+1)) (n+2))
  rw [show fn (n+2) = bump (fn (n+1)) from Function.iterate_succ_apply' ..]
  exact nfp_le_fp (diag_normal _).monotone (bump _).norm.strictMono.le_apply (deriv_fp (diag_normal _) _).le

def old := fromLimit 0 [2,1,1,1,1,1,1,1,2,2,1,1,1,1,1,1]
def limitPair := fromLimit 0 [2,1,1,1,1,1,1,1,2,2,1,1,1,1,1]
def controller := fromLimit 0 [2,1,1,1,1,1,1,1,2,2,1,1,1,1]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem controller_address : controller = crown double base four := by
  change run op (fromLimit 0 [2]) (List.replicate 7 1 ++ [2,2] ++ List.replicate 4 1) = _
  rw [from02];cbv

theorem controller_path : Path IBLP.D controller := by
  change Path IBLP.D (run op (fromLimit 0 [2]) (List.replicate 7 1 ++ [2,2] ++ List.replicate 4 1))
  rw [from02];exact below_run Path.belowB _

theorem limit_address : limitPair = loop four := by
  change op controller 1 = _
  rw [controller_address];cbv

theorem limit_path : Path IBLP.D limitPair := controller_path.next 1 ((sound030.ofPath controller_path).always _)

theorem controller_rank : R controller = nfp (slope diagonal epsilon) (R (fromLimit 0 [1])+1) := by
  have p := controller_path
  rw [controller_address] at p ⊢
  rw [from01];exact double_control.crown_rank base_regular (by decide) p

theorem limit_rank : R limitPair = ⨆ n : ℕ, nfp (diag (fn (n+1))) (R (fromLimit 0 [1])+1) := by
  have p := limit_path
  rw [limit_address] at p ⊢
  rw [from01];exact loop_rank (by decide) p

theorem limit_lt : R limitPair < type Before := by
  rw [limit_rank,from01];exact loop_lt (YNext.one.trans_lt strict_bounds.1)

set_option maxRecDepth 16384 in
theorem strict_bounds_pair : R old < R limitPair ∧ R limitPair < type Before ∧ R limitPair < R controller := by
  refine ⟨step_lt (sound030.ofPath limit_path) ⟨?_,1,rfl⟩,limit_lt,
    step_lt (sound030.ofPath controller_path) ⟨?_,1,rfl⟩⟩
  · rw [limit_address];decide
  rw [controller_address];decide

#print axioms controller_rank
#print axioms limit_rank
#print axioms limit_lt
#print axioms strict_bounds_pair
end
end OrdinalBridge.TbmsLower.Higher
