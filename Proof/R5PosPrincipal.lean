import R5PosLift
import R5AdmissibleDomainOrder

/-! 普通全型在任意两项的序数加法下封闭。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
namespace R5Pos
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open R5AdmissibleDomain R4Validity

theorem seed_shift (n : ℕ) : raise 1 2 (limitChild (n+1)) = sh (limitChild (n+1)) := by
  have s (i j : ℕ) (hi : 0 < i) : raise 1 2 (stair i j) = sh (stair i j) := by
    induction j generalizing i with
    | zero => rfl
    | succ j ih =>
      simp only [stair,sh,raise,raiseColumn,bump,show ¬i < 1 by omega,Nat.not_lt_zero,if_false]
      rw [ih _ (by omega)]
  rw [limitChild,stair,Expr.append_snoc,Expr.append_nil,sh,raise,raise,raiseColumn,raiseColumn,s 2 n (by decide)];rfl

def into (n : ℕ) (x : Expr) := (limitChild (n+1)).append (sh x)

theorem into_lt (n : ℕ) (x y : Expr) : ExprLt (into n x) (into n y) ↔ ExprLt x y := by
  have p (l : List Column) (a b : Expr) :
      lexRun ((l ++ a.columns).map columnCmp) (l ++ b.columns) = TBMS.Native.cmp a b := by
    induction l with
    | nil => rw [List.nil_append,List.nil_append,TBMS.Native.cmp,expr_comparators]
    | cons c t ih => simp only [List.cons_append,List.map_cons,lexRun,(columnCmp_eq_iff c c).mpr rfl,ih]
  unfold ExprLt
  rw [into,into,TBMS.Native.cmp,expr_comparators,Expr.columns_append,Expr.columns_append,p,compare_sh]

theorem into_step (n : ℕ) (x y : Expr) (u : Raw.Step x y) : Raw.Step (into n x) (into n y) := by
  obtain ⟨ny,i,g⟩ := u
  refine ⟨?_,i,run_sh y ny _ _ 0 0 i rfl g⟩
  intro h
  have q := congrArg (fun a : Expr => a.columns.length) h
  simp [into,Expr.columns_append,limitChild,one,Expr.columns] at q

def point (n : ℕ) : BTBMS.Std := ⟨BTBMS.seed (n+1),.seed _⟩

theorem shifted (w : GlobalWO) (n : ℕ) (x : BTBMS.Std) (h : x.val ≤ (point n).val) :
    ∃ z : BTBMS.Std, enc z.val = into n (enc x.val) := by
  have gx : Generated (limitChild (n+1)) := ⟨n+1,.refl⟩
  have p : Path (enc x.val) (limitChild (n+1)) := by
    rcases h.lt_or_eq with l|e
    · have a := (local_iff_stop _).mp ((global_iff.mp w) (n+1))
      have t := (lt_iff _ _).mpr (show x.val < BTBMS.seed (n+1) from l)
      rw [enc_seed] at t
      exact (reachable a gx (generated_of_std x.property) t).to_reflTransGen
    rw [e,show (point n).val=BTBMS.seed (n+1) from rfl,enc_seed]
  have u : Path (into n (enc x.val)) (into n (limitChild (n+1))) :=
    Relation.ReflTransGen.lift (into n) (fun a b g => into_step n a b g) _ _ p
  have g := seeds_twice n
  rw [seed_shift] at g
  obtain ⟨z,s,t⟩ := (generated_iff _).mp (generated g u)
  exact ⟨⟨z,s⟩,t⟩

noncomputable def rk (w : GlobalWO) (a : BTBMS.Std) := @Ordinal.typein _ BTBMS.Std.lt w a

theorem embedding (w : GlobalWO) (n : ℕ) (x z : BTBMS.Std) (h : x.val ≤ (point n).val)
    (g : enc z.val = into n (enc x.val)) : rk w (point n) + rk w x ≤ rk w z := by
  letI := w
  induction x using w.wf.induction generalizing z with
  | h x ih =>
    by_cases hx : rk w x = 0
    · rw [hx,add_zero]
      apply le_of_not_gt
      intro u
      have t := (lt_iff _ _).mpr (show z.val < (point n).val from (Ordinal.typein_lt_typein BTBMS.Std.lt).mp u)
      rw [g,show enc (point n).val = into n .nil by rw [point,into,sh,raise,Expr.append_nil];exact enc_seed (n+1),into_lt] at t
      cases e : enc x.val <;> rw [e] at t <;> simp [ExprLt,TBMS.Native.cmp,expr_comparators,Expr.columns] at t
      · cases t
      rename_i a c;cases e : a.columns <;> rw [e] at t <;> cases t
    apply (Ordinal.add_le_iff hx).mpr
    intro a ha
    obtain ⟨y,rfl⟩ := Ordinal.typein_surj BTBMS.Std.lt (ha.trans (Ordinal.typein_lt_type _ x))
    have l : y.val < x.val := (Ordinal.typein_lt_typein BTBMS.Std.lt).mp ha
    have b := l.le.trans h
    obtain ⟨v,t⟩ := shifted w n y b
    apply lt_of_le_of_lt (ih y l v b t)
    apply (Ordinal.typein_lt_typein BTBMS.Std.lt).mpr
    apply (lt_iff _ _).mp
    rw [t,g,into_lt];exact (lt_iff _ _).mpr l

theorem principal (w : GlobalWO) : Ordinal.IsPrincipal (· + ·) (B w) := by
  letI := w
  intro a b ha hb
  obtain ⟨x,rfl⟩ := Ordinal.typein_surj BTBMS.Std.lt ha
  obtain ⟨y,rfl⟩ := Ordinal.typein_surj BTBMS.Std.lt hb
  obtain ⟨m,u⟩ := cover x.property
  obtain ⟨k,v⟩ := cover y.property
  let n := max m k
  have l : x.val < (point n).val := lt_of_le_of_lt u (seed_strict (show m < n+1 by dsimp [n];omega))
  have s : y.val ≤ (point n).val := v.trans (seed_strict.monotone (show k ≤ n+1 by dsimp [n];omega))
  obtain ⟨z,g⟩ := shifted w n y s
  have t : rk w x ≤ rk w (point n) := ((Ordinal.typein_lt_typein BTBMS.Std.lt).mpr l).le
  exact lt_of_le_of_lt ((add_le_add_left t _).trans (embedding w n y z s g)) (Ordinal.typein_lt_type _ z)
#print axioms principal
end R5Pos
