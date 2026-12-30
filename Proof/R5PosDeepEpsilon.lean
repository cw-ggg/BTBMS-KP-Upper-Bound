import R5PosDeepPower
/-! 两个同阶普通种子给出全型的 ε 不动点性质。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
namespace R5Pos.Deep
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope
variable {x a b y h : Expr} {c d : Column} {i r n k s t j : ℕ} {A T : Stack} {f : Focus}
open R4Validity R5AdmissibleDomain Tower
open scoped Ordinal

def pair (a : Expr) := a.snoc ((head 1 .nil).snoc 1 .nil)

theorem pair_std (n : ℕ) : Generated (pair (limitChild (n+2))) := by
  let h := stair 2 (n+1)
  let a := one.snoc (head 1 h)
  have u := hit (seed_control (n+1)) (block_double h)
  have v : Generated (mark 2 a) := generated u (Archive.atom u (.inside (.columns List.nil_prefix)))
  have t := hit v (block_return h)
  have eq : raise 2 1 h = single (head 3 (raise 2 1 (stair 3 n))) := by rw [show h=stair _ _ by rfl,stair];rfl
  rw [eq] at t
  have q : Generated (a.snoc (head 1 (mark 3 .nil))) :=
    generated t (Archive.atom t (.inside (.inside (.columns List.nil_prefix))))
  have b : Raw.fs (a.snoc (head 1 (mark 3 .nil))) 1 = some (a.snoc ((head 1 .nil).snoc 1 .nil)) := rfl
  exact hit q b

theorem seed_image (n : ℕ) : Generated (extend (limitChild (n+2)) (limitChild (n+2))) := by
  let h := stair 2 (n+1)
  let a := one.snoc (head 1 h)
  have c := pair_std n
  have k : Raw.fs (a.snoc ((head 1 .nil).snoc 1 .nil)) 1 =
      some ((mark 1 a).snoc (head 3 (raise 1 2 h))) := by
    simp [Raw.fs,a,head,mark,run,one,locate,splice,Expr.columns,retain,Column.entries,loop,prepend,
      replace,fixed0,raise,raiseColumn,Expr.ofColumns,bump,Column.ofEntries,raised]
  have g := hit c k
  have ep : raise 1 2 h = sh h := by
    have z := seed_shift (n+1)
    rw [limitChild,stair,Expr.append_snoc,Expr.append_nil,sh,raise,raise,raiseColumn,raiseColumn] at z
    exact (Column.snoc.inj (Expr.snoc.inj z).2).2.2
  have la : limitChild (n+2) = a := rfl
  rw [ep] at g
  rw [la,show a = one.snoc (head 1 h) by rfl,ext_snoc,show one=Expr.nil.snoc .nil by rfl,ext_snoc]
  exact g

theorem seed_bound (w : GlobalWO) (n : ℕ) :
    rk w (point (n+1)) * ω ^ rk w (point (n+1)) < B w := by
  letI := w
  obtain ⟨v,h,t⟩ := (generated_iff _).mp (seed_image n)
  have q : enc (point (n+1)).val = limitChild (n+2) := enc_seed (n+2)
  exact (power (k:=0) w (point (n+1)) (point (n+1)) ⟨v,h⟩ (by rw [q];rfl)
    ⟨_,q⟩ (by rw [q,weave,Nat.zero_mul,fixed0];exact t)).trans_lt (Ordinal.typein_lt_type _ _)

theorem large (w : GlobalWO) {a : Ordinal.{0}} (ha : a < B w) : ∃ n, a < rk w (point (n+1)) := by
  letI := w
  obtain ⟨x,rfl⟩ := Ordinal.typein_surj BTBMS.Std.lt ha
  obtain ⟨n,u⟩ := cover x.property
  have l : x.val < (point (n+1)).val := lt_of_le_of_lt u (seed_strict (show n<n+2 by omega))
  exact ⟨n,(Ordinal.typein_lt_typein BTBMS.Std.lt).mpr l⟩

theorem mixed (w : GlobalWO) {a b : Ordinal.{0}} (ha : a < B w) (hb : b < B w) : a * ω ^ b < B w := by
  obtain ⟨n,h⟩ := large w (max_lt ha hb)
  obtain ⟨p,q⟩ := max_lt_iff.mp h
  exact (mul_le_mul_left p.le _).trans_lt ((mul_le_mul_right
    (Ordinal.opow_le_opow_right Ordinal.omega0_pos q.le) _).trans_lt (seed_bound w n))

theorem principal_mul (w : GlobalWO) : Ordinal.IsPrincipal (· * ·) (B w) := by
  intro a b ha hb
  exact (mul_le_mul_right (Ordinal.right_le_opow b Ordinal.one_lt_omega0) a).trans_lt (mixed w ha hb)

theorem omega_power (w : GlobalWO) {a : Ordinal.{0}} (ha : a < B w) : ω ^ a < B w := by
  letI := w
  have h : rk w (point 0) < rk w (point 1) :=
    (Ordinal.typein_lt_typein BTBMS.Std.lt).mpr (seed_strict (by decide : 1 < 2))
  have p : 0 < rk w (point 1) := bot_le.trans_lt h
  have q : (1 : Ordinal) ≤ rk w (point 1) := by simpa only [Order.succ_eq_add_one,zero_add] using Order.succ_le_iff.mpr p
  simpa only [one_mul] using mixed w (q.trans_lt (Ordinal.typein_lt_type _ (point 1))) ha

theorem epsilon (w : GlobalWO) : ω ^ B w = B w := by
  letI := w
  have e : B w = ⨆ n : ℕ, rk w (point (n+1)) := by
    apply le_antisymm
    · apply le_of_forall_lt
      intro a ha
      obtain ⟨n,h⟩ := large w ha
      exact h.trans_le (Ordinal.le_iSup _ n)
    exact Ordinal.iSup_le (fun n => (Ordinal.typein_lt_type _ _).le)
  apply le_antisymm _ (Ordinal.right_le_opow _ Ordinal.one_lt_omega0)
  conv => lhs;rhs; rw [e]
  rw [(Ordinal.isNormal_opow Ordinal.one_lt_omega0).map_iSup Ordinal.bddAbove_of_small]
  apply Ordinal.iSup_le
  intro n
  exact (omega_power w (Ordinal.typein_lt_type _ _)).le

#print axioms mixed
#print axioms principal_mul
#print axioms epsilon
end R5Pos.Deep
