import R5KHostForestGap
import R5KHostForestRepeat

/-! 以同一固定种子接真实整块，再接整个无限块。下部地址独立于末块的程序和票号。 -/
set_option autoImplicit false
noncomputable section
namespace R5KHostForest
open OneY.PairPTO OneY.PairPTO.ACA Calibration OmegaY.PTO.Gap Ordinal
open R5KFullRoute R5KUniformSource R5KFairOrdinary
open R5KLowerGap (fourth)
open R5KWideTransfer (Game Step count iff_game Delivery Pack deliver)
open R5TRExtraComplete (globalWO)
open scoped Classical Ordinal

variable {a b : ℕ} {E F H : BTBMS.Std} {i j : Row host} {Q : Declared.Order}

theorem up (s : Step E F) (u : E.val ≤ H.val) : Step H F := by
  refine ⟨s.1.trans_le u,fun L => ?_⟩
  obtain ⟨k,v⟩ := s.2 L
  refine ⟨k,fun t p => ?_⟩
  obtain ⟨r,G,h,g,w⟩ := v t p
  exact ⟨r,G,h.trans_le u,g,w⟩

def Placed (E : BTBMS.Std) (Q : Declared.Order) (z : ℕ → BTBMS.Std) :=
  (∀ i : Row Q, Step E (z i.val)) ∧
  ∀ i j : Row Q, Prior Q i j → Step (z j.val) (z i.val)

theorem Placed.game {z : ℕ → BTBMS.Std} (h : Placed E Q z) : Game E Q := by
  refine ⟨fun i F => z i.val = F,fun i => (h.1 i).move,?_⟩
  rintro j F rfl i l
  exact (h.2 i j l).move

open Wire (chain)

abbrev budget := count (chain 2)

theorem gain : count R5KWideSeed.top < budget :=
  R5KWideTransfer.growth ((Wire.step 1).lower (R5KWideTransfer.above 0).le)

theorem increasing : StrictMono (fun n => (chain n).val) := strictMono_nat_of_lt_succ
  (fun n => (Wire.step n).1)

theorem from_seed (n : ℕ) : Step fourth (chain n) := by
  apply up (Wire.step n)
  exact (R5KUpper.reach_lt (.seed 4) (by decide +kernel)
    (R5KWideTransfer.gate.reach.then_pos (.single (R5KWideTransfer.issue _)))).le

def digit (i : Row host) := if h : rankAt i < ω then (lt_omega0.mp h).choose else 0

theorem digit_spec (h : massAt (tag i) = ω) : rankAt i = ↑(digit i) := by
  have t := (rank_lt i).trans_eq h
  rw [digit,dif_pos t]
  exact (lt_omega0.mp t).choose_spec

def seat (a : ℕ) (i : Row host) := if tag i ≤ a then (fixed (chain 2)).atRow i
  else chain (digit i + 3)

def mark (a i : ℕ) := if h : inside host i then seat a ⟨i,h⟩ else fourth

def region (a b : ℕ) (i : Row host) := branch budget a i ∨ tag i = b

theorem seat_entry (h : massAt a ≤ budget) (l : a < b) (u : region a b i) :
    Step fourth (seat a i) := by
  unfold seat
  split
  · rename_i t
    exact up ((fixed _).enter _ (fit h (u.resolve_right (fun e => l.not_ge (e ▸ t))))) (from_seed 2).1.le
  exact from_seed _

theorem seat_drop (h : massAt a ≤ budget) (l : a < b) (e : massAt b = ω)
    (u : region a b i) (v : region a b j) (t : Prior host i j) : Step (seat a j) (seat a i) := by
  have low {k : Row host} (g : branch budget a k) : tag k ≤ a := g.elim (fun z => z.1.le) Eq.le
  have m : tag i ≤ tag j := R5KSeedSource.asc RawModel.standardModel _ _ t
  rcases v with q|q
  · have p := u.resolve_right (fun r => l.not_ge (r ▸ (m.trans (low q))))
    rw [seat,seat,if_pos (low p),if_pos (low q)]
    exact ((fixed (chain 2)).effect h p q t).2.1
  rw [seat,if_neg (l.trans_eq q.symm).not_ge]
  rcases u with p|p
  · rw [seat,if_pos (low p)]
    exact up ((fixed (chain 2)).enter _ (fit h p)) (increasing.monotone (by omega))
  rw [seat,if_neg (l.trans_eq p.symm).not_ge]
  have r := inside_inc t (p.trans q.symm)
  rw [digit_spec (i:=i) (by rw [p,e]),digit_spec (i:=j) (by rw [q,e])] at r
  have z := Nat.cast_lt.mp r
  exact up (Wire.step (digit i + 3)) (increasing.monotone (by omega))

theorem attach (p : test a) (h : massAt a ≤ budget) (q : test b) (l : a < b)
    (e : massAt b = ω) : ∃ Q, SourceTree Q ∧ Q.rel = host.rel ∧ Placed fourth Q (mark a) ∧
    Game fourth Q ∧ ∀ i, inside Q i ↔ inside host i ∧
      ((key i < a ∧ repeatable budget (key i) ∨ key i = a) ∨ key i = b) := by
  obtain ⟨P,t,r,k⟩ := actualBranch budget p
  let s := extract q
  have cut : R5KSeedSource.Split P s.seq b := ⟨r,s.same,
    fun i g => ((((k i).mp g).2).elim (fun x => x.1.le) Eq.le).trans_lt l,
    fun i g => ((s.rows _).mp g).ge⟩
  obtain ⟨Z,c,u,_,v⟩ := cut.combine t.1 s.tree.1
  have d (i) : inside Z i ↔ inside host i ∧
      ((key i < a ∧ repeatable budget (key i) ∨ key i = a) ∨ key i = b) := by
    rw [v,k,s.rows]
    conv_rhs => rw [and_or_left]
    exact or_congr Iff.rfl (and_iff_right_of_imp fun (f : key i = b) => (link.agree _).mpr
      (show test (key i) from f.symm ▸ q)).symm
  let row (i : Row Z) : Row host := ⟨i.val,((d _).mp i.property).1⟩
  have g (i : Row Z) : region a b (row i) := ((d _).mp i.property).2
  have z (i : Row Z) : mark a i.val = seat a (row i) := dif_pos (row i).property
  have placed : Placed fourth Z (mark a) := by
    constructor
    · intro i; rw [z]; exact seat_entry h l (g i)
    intro i j f
    rw [z,z]
    apply seat_drop h l e (g i) (g j)
    change standard Z.rel _ _ at f
    rw [c] at f
    exact f
  exact ⟨Z,u,c,placed,placed.game,d⟩

end R5KHostForest
