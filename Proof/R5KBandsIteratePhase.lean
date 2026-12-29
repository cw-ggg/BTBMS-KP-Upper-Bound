import R5KBandsIterateScale

/-! 每提高一档即可在同一真边以下完成前档闭包的全部有限次迭代。 -/
set_option autoImplicit false
noncomputable section
namespace R5KBandsIterate
open Ordinal OneY.PairPTO OmegaY.PTO Gap R5KFullRoute
open R5KLowerRestart.FairRun
open R5KPriceRanks.Moving (C val)
open R5KGraphCeiling (atFloor subrank floor_le below upper)

def phase (k : ℕ) : O → O := Nat.rec limit (fun _ f x => ⨆ n : ℕ, f^[n] x) k

def envelope (x : O) := ⨆ k : ℕ, phase k x

theorem phase_step (k : ℕ) (x : O) : phase (k+1) x = ⨆ n : ℕ, (phase k)^[n] x := rfl

theorem phase_grows (k : ℕ) (x : O) : x < phase k x := by
  induction k with
  | zero => exact (growth _ _).trans (limit_above x)
  | succ k ih => rw [phase_step]; exact Ordinal.lt_iSup_iff.mpr ⟨1,ih⟩

theorem phase_under (k : ℕ) (x : O) : phase k x < envelope x := by
  refine Ordinal.lt_iSup_iff.mpr ⟨k+1,?_⟩
  rw [phase_step]; exact Ordinal.lt_iSup_iff.mpr ⟨2,phase_grows k _⟩

theorem paid (o : OrderD) (k : ℕ) {p E : C} (e : Edge (5+k) (val p) (val E))
    {x : O} (l : x < pos o p) : phase k x ≤ pos o p := by
  induction k generalizing p E x with
  | zero =>
    apply Ordinal.iSup_le
    intro n
    suffices cross^[n] x < pos o p from this.le
    induction n with
    | zero => exact l
    | succ n ih => rw [Function.iterate_succ_apply']; exact (root e).closed o ih ih
  | succ k ih =>
    rw [phase_step]
    apply Ordinal.iSup_le
    intro n
    suffices (phase k)^[n] x < pos o p from this.le
    induction n with
    | zero => exact l
    | succ n a =>
      obtain ⟨z,h⟩ := name o (a.trans (under o p))
      obtain ⟨v,t,b⟩ := insert (p:=p) (E:=E) (n:=5+k) e [z] (by simpa using (inc o).lt_iff_lt.mp (h.trans_lt a))
      rw [Function.iterate_succ_apply',← h]
      exact (ih t (inc o (b _ List.mem_cons_self))).trans_lt (inc o (show v < p from t.lt))

theorem phase_gap (o : OrderD) (k n : ℕ) {x : O} (l : x < endpoint o n) :
    phase k x < endpoint o (n+5+k) := by
  letI := o
  obtain ⟨v,⟨p,m,e⟩,t⟩ := atFloor o (n+5+k)
  have small : v < graph.a := (typein_lt_typein _).mp
    (t.trans_lt ((R5KGraphCeiling.below o _).trans_le (upper o)))
  let a : C := ⟨p,m.trans small⟩
  let b : C := ⟨v,small⟩
  obtain ⟨y,u,w⟩ := graph.reflect n e (R5KLowerGap.between _).1 (R5KLowerGap.prices (by omega))
  have low : endpoint o n ≤ pos o a := (floor_le (o:=o) (v:=p)
    ⟨⟨y,u.trans p.property⟩,u,w⟩).trans_eq (subrank o a).symm
  exact (paid o k (p:=a) (E:=b) (R5KFairCompile.lower e (by omega)) (l.trans_le low)).trans_lt
    ((subrank o a).trans_lt (((typein_lt_typein _).mpr m).trans_eq t))

theorem envelope_le (o : OrderD) {x : O} (l : x < threshold o) : envelope x ≤ threshold o := by
  obtain ⟨n,b⟩ := Ordinal.lt_iSup_iff.mp l
  exact Ordinal.iSup_le fun k => ((phase_gap o k n b).trans (R5KGraphCeiling.below o _)).le

theorem above_threshold (o : OrderD) {x : O} (l : x < cutRank o) : envelope x ≤ cutRank o := by
  obtain ⟨y,rfl⟩ := name o l
  apply Ordinal.iSup_le
  intro k
  obtain ⟨p,E,e,w⟩ := supply (5+k) [y]
  exact (paid o k e (inc o (w y List.mem_cons_self))).trans (under o p).le

theorem extend (o : OrderD) : bound < envelope omegaType ∧ envelope omegaType ≤ threshold o ∧
    threshold o < limit (threshold o) ∧ limit (threshold o) < envelope (threshold o) ∧
    envelope (threshold o) ≤ cutRank o ∧ mass o = cutRank o + 1 :=
  ⟨phase_under 1 _,envelope_le o ((R5KGraphCeiling.first o).trans (R5KGraphCeiling.below o _)),
    phase_grows 0 _,phase_under 0 _,above_threshold o (R5KGraphCeiling.strict o),
    R5KGraphCeiling.mass_eq o⟩

theorem enlarged {Q : Declared.Order} (h : Q.otp ≤ envelope omegaType) :
    Handles Q ∧ (OrderD → Hosted Q) := by
  have t (o : OrderD) := (h.trans (extend o).2.1).trans_lt (R5KGraphCeiling.strict o)
  exact ⟨R5KPriceRanks.handles_iff.mpr (fun o => ((t o).trans (mass_lt o)).le),fun o => hosted o (t o)⟩

end R5KBandsIterate
