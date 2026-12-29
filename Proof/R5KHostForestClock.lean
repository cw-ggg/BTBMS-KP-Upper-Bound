import R5KHostForestLabels

/-! 以每个标签的真实整块序型记账。任一可单独处理的末块可接到其前面所有可重复块之后。 -/
set_option autoImplicit false
noncomputable section
namespace R5KHostForest
open OneY.PairPTO OneY.PairPTO.ACA Calibration OmegaY.PTO.Gap
open Ordinal R5KFullRoute R5KUniformSource R5KFairOrdinary
open scoped Classical Ordinal

variable {a b n : ℕ} {T : Presentation} {x d : O}

def massAt (a : ℕ) : O := if h : test a then (extract h).seq.otp else 0

theorem mass_of (v : test a) : massAt a = (extract v).seq.otp := dif_pos v

theorem mass_stamp (k : NoSearch T.index) (v : test (stamp n T.index)) :
    massAt (stamp n T.index) = T.otp := (mass_of v).trans ((extract v).size k)

theorem mass_low (v : test a) : massAt a < κ :=
  (mass_of v).trans_lt (source_iff.mp ⟨_,(extract v).tree,rfl⟩)

theorem absorbs (l : x < κ) (u : κ ≤ d) : x + d = d := by
  have p := isPrincipal_add_omega0_opow (epsilonAbove x)
  rw [epsilonAbove_fixed] at p
  have v := (R5KClosure.jump l).le.trans u
  calc
    _ = x + (epsilonAbove x + (d - epsilonAbove x)) := by rw [Ordinal.add_sub_cancel_of_le v]
    _ = d := by rw [← add_assoc,p.add_eq_right (epsilonAbove_lt _),Ordinal.add_sub_cancel_of_le v]

abbrev repeatable (d : O) (a : ℕ) := massAt a + d = d

def load (d : O) : ℕ → O := Nat.rec 0 fun i t => if repeatable d i then t + massAt i else t

theorem load_mono (d : O) : Monotone (load d) := by
  apply monotone_nat_of_le_succ
  intro i
  change load d i ≤ if _ then _ else _
  split
  · exact le_self_add
  exact le_rfl

theorem load_eq (d : O) (a : ℕ) : load d a + d = d := by
  induction a with
  | zero => exact zero_add _
  | succ a ih =>
    change (if repeatable d a then load d a + massAt a else load d a) + d = d
    split
    · rw [add_assoc,show massAt a + d = d by assumption,ih]
    exact ih

abbrev tag (i : Row host) := key i.val

theorem accepted (i : Row host) : test (tag i) := (link.agree _).mp i.property

def rankAt (i : Row host) : O :=
  let s := extract (accepted i)
  @typein _ (Prior s.seq) s.seq.wo ⟨i.val,(s.rows _).mpr rfl⟩

theorem rank_lt (i : Row host) : rankAt i < massAt (tag i) := by
  rw [mass_of (accepted i)]
  letI := (extract (accepted i)).seq.wo
  exact typein_lt_type _ _

theorem inside_inc {i j : Row host} (h : Prior host i j) (e : tag i = tag j) : rankAt i < rankAt j := by
  let s := extract (accepted i)
  letI := s.seq.wo
  have shift (a b : ℕ) (v : test a) (w : test b) (l : a = b) (n : ℕ)
      (u : key n = a) (k : key n = b) :
      @typein _ (Prior (extract v).seq) (extract v).seq.wo ⟨n,((extract v).rows _).mpr u⟩ =
      @typein _ (Prior (extract w).seq) (extract w).seq.wo ⟨n,((extract w).rows _).mpr k⟩ := by
    subst b; rfl
  have t := shift _ _ (accepted i) (accepted j) e j.val e.symm rfl
  refine LT.lt.trans_eq ?_ t
  exact (typein_lt_typein (Prior s.seq)).mpr
    (show standard s.seq.rel i.val j.val by rw [s.same]; exact h)

def slot (d : O) (i : Row host) : O := load d (tag i) + rankAt i

theorem slot_bound (i : Row host) (h : massAt (tag i) ≤ d) : slot d i < d :=
  (add_lt_add_right ((rank_lt i).trans_le h) _).trans_eq (load_eq _ _)

theorem slot_next (i : Row host) (h : repeatable d (tag i)) : slot d i < load d (tag i+1) := by
  change _ < if repeatable d (tag i) then load d (tag i) + massAt (tag i) else load d (tag i)
  rw [if_pos h]
  exact add_lt_add_right (rank_lt i) _

theorem slot_inc {i j : Row host} (h : Prior host i j)
    (k : tag i < tag j → repeatable d (tag i)) : slot d i < slot d j := by
  have m : tag i ≤ tag j := R5KSeedSource.asc RawModel.standardModel _ _ h
  rcases m.lt_or_eq with l|e
  · exact (slot_next i (k l)).trans_le ((load_mono d l).trans le_self_add)
  rw [slot,slot,e]
  exact add_lt_add_right (inside_inc h e) _

def branch (d : O) (a : ℕ) (i : Row host) :=
  tag i < a ∧ repeatable d (tag i) ∨ tag i = a

theorem fit (l : massAt a ≤ d) {i : Row host} (p : branch d a i) : massAt (tag i) ≤ d := by
  rcases p with ⟨_,e⟩|e
  · exact le_self_add.trans_eq e
  rw [e]; exact l

theorem earlier {i j : Row host} (p : branch d a i) (q : branch d a j) (h : Prior host i j) :
    slot d i < slot d j := by
  apply slot_inc h
  intro t
  exact (p.resolve_right ((t.trans_le (q.elim (fun v => v.1.le) Eq.le)).ne)).2

end R5KHostForest
