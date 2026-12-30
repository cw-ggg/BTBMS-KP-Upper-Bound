import R5PosEnumMatch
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

def floor (b : Brick) (V : Diagram) := V ++ block b V []
def trunk (b : Brick) (V : Diagram) := floor b V ++ row (V.length+1) (floor b V).length

def top (b : Brick) (V : Diagram) := trunk b V ++
  [⟨3,[0,1,V.length+1,(floor b V).length+1,(trunk b V).length+1],[]⟩]

def joint (b : Brick) (V : Diagram) (r : Rows (trunk b V)) :=
  socket (floor b V) (row (V.length+1) (floor b V).length) r (by simp [row])

theorem top_cut (b : Brick) (V : Diagram) : (active (top b V)).pivot = 1 := by rw [top,lastLine];rfl

theorem top_op (p : Path IBLP.D (top b V)) (r : Rows (trunk b V)) (i : ℕ) :
    op (top b V) (i+2) = (joint b V r).rep (i+2) := by
  apply repeat_op _ p _ (top_cut b V)
  · funext i
    rw [top,lastLine]
    cases i with
    | zero => rfl
    | succ i =>
      rw [Link.succ]
      change _ = (trunk b V).length+(i+1)
      simp [Line.ap,Line.minPt,Line.pivot,Line.atN,Line.count];omega
  exact List.dropLast_concat

theorem joint_eq (r : Rows (trunk b V)) (Y : Diagram) : (joint b V r).join Y = V ++ block b V [Y] := by
  rw [show [Y] = [] ++ [Y] from rfl,endSeat]
  exact (seat_join r Y).symm

def price (F : Base) (x : Ordinal.{0}) := nfp F.diagonal (Order.succ x)

theorem above (F : Base) (x : Ordinal.{0}) : x < price F x := Order.succ_le_iff.mp (le_nfp _ _)

theorem price_fp {x : Ordinal.{0}} (l : θ < price F x) : F.level θ (price F x) = price F x := by
  have h : F.diagonal (price F x) = price F x := nfp_fp F.continuous _
  exact (congrArg (F.level θ) h.symm).trans ((F.fp l).trans h)

theorem price_closed {x : Ordinal.{0}} (l : θ < price F x) (u : a < price F x) : F.level θ a < price F x :=
  ((F.regular θ).strictMono u).trans_eq (price_fp l)

theorem top_rank (ok : Match b F) (v : 0 < V.length) (p : Path IBLP.D (top b V)) :
    R (top b V) = price F (R V) := by
  have g : Path IBLP.D (trunk b V) := p.trans (Path.append _ _)
  have r := (sound030.ofPath g).rows
  let s := joint b V r
  have e (n : ℕ) : s.rep (n+1) = V ++ block b V [s.rep n] := (s.rep_next n).trans (joint_eq r _)
  have path (n : ℕ) : Path IBLP.D (s.rep n) := by
    match n with
    | 0 => exact Path.ofPrefix List.nil_prefix
    | 1 => rw [s.rep_next,show s.rep 0 = [] from rfl,s.join_empty];exact g
    | n+2 =>
      rw [←top_op p r]
      exact p.next _ ((sound030.ofPath p).always _)
  have eq : R (top b V) = ⨆ n : ℕ, R (s.rep (n+2)) := by
    rw [expand_lim (sound030.ofPath p) (by rw [top_cut];decide)]
    exact iSup_congr fun n => congrArg IBLP.Shift.R (top_op p r n)
  have lt (n : ℕ) : R (s.rep (n+2)) < R (top b V) := by
    rw [←top_op p r];exact step_lt (sound030.ofPath p) ⟨by simp [top],_,rfl⟩
  have base := above F (R V)
  have z : 0 < price F (R V) := bot_le.trans_lt base
  have eps : ω ^ price F (R V) = price F (R V) := by
    have f := price_fp z
    exact (congrArg (ω ^ ·) f.symm).trans ((ok.epsilon _ _).trans f)
  have add := isPrincipal_add_omega0_opow (price F (R V))
  rw [eps] at add
  have one : 1 < price F (R V) := by
    simpa only [opow_zero,eps] using (isNormal_opow one_lt_omega0).strictMono z
  have bound (n : ℕ) : R (s.rep n) < price F (R V) := by
    induction n with
    | zero => change R [] < _;rw [rank_empty];exact z
    | succ n ih =>
      have u := path (n+1)
      rw [e] at u ⊢
      have l : mass [s.rep n] < price F (R V) := by
        simpa only [mass,add_zero,eps] using (isNormal_opow one_lt_omega0).strictMono ih
      exact (bounded ok [s.rep n] (by simpa [Valid] using path n) v u (a:=R V) (F.regular _).strictMono.le_apply).trans_lt
        (price_closed l (add base one))
  refine le_antisymm (eq.trans_le (Ordinal.iSup_le fun n => (bound _).le)) ?_
  have base' : R V < R (top b V) := by
    have t := path 2
    rw [e] at t
    exact (block_strict t).trans ((congrArg IBLP.Shift.R (e 1)).symm.trans_lt (lt 0))
  apply nfp_le_fp F.continuous.monotone (Order.succ_le_iff.mpr base')
  conv => lhs;rhs;rw [eq]
  rw [F.continuous.map_iSup bddAbove_of_small]
  apply Ordinal.iSup_le
  intro n
  have u := path (n+2+1)
  rw [e] at u
  have h : R (s.rep (n+2)) ≤ mass [s.rep (n+2)] := by
    rw [mass,mass,add_zero];exact right_le_opow _ one_lt_omega0
  have k : 0 < R (s.rep (n+2)) := by
    have t := path (n+2)
    rw [e] at t ⊢
    exact bot_le.trans_lt (block_strict t)
  apply le_trans _ ((congrArg IBLP.Shift.R (e (n+2))).symm.trans_lt (lt (n+1))).le
  rw [Base.diagonal,F.above k.ne',derivFamily_zero]
  apply nfpFamily_le_fp (fun i => (F.regular _).monotone) bot_le
  intro i
  exact (block_fixed ok v (by simpa [Valid] using path (n+2)) u (i.property.trans_le h)).le

#print axioms top_rank

end R5Pos.EnumGraph
