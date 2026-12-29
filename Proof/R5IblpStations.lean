import R5IblpCut
import TR.Corridor

/-! The least physical diagram supporting a given reserve. Costs refer to
    Station.Position.n, not to the length of a diagram or a proof. -/
namespace R5IblpStations
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.Fragments
open GapStudy.Station IBLP IBLP.Shift IBLP.WF030
noncomputable section
abbrev Q := TR.seed 0
abbrev P := op IBLP.D 1

/-- Specialization of Station.Seed.init retaining its actual diagram. -/
theorem actual (n : ℕ) : ∃ w : Position 0, w.n=n ∧ w.X=expand Q n := by
  obtain ⟨E,b⟩ := (Seed.rolls 0).repeat_all n
  have a (i) (l : i≤n) : Across 0 E 0 0 i (i+1) := by
    have q : Across 0 (Seed.book 0) 0 0 0 1 := fun _ t => (Seed.rolls 0).low _ (Nat.lt_succ_of_le t)
    have t := (b.moved i l).across q (by rw [floor_one];exact le_rfl)
    rwa [Seed.shift_point,Seed.shift_point,Nat.zero_add,Nat.add_comm 1] at t
  let r : Rack 0 E 0 Nat.succ n := ⟨a 0 (Nat.zero_le _),fun _ p => a _ p⟩
  have t := b.path
  rw [Seed.shift_point,Nat.add_comm 1,floor_one] at t
  exact ⟨⟨_,_,_,_,_,r,t⟩,rfl,rfl⟩

def heights (n : ℕ) := {a : Ordinal.{0} | ∃ w : Position 0, n ≤ w.n ∧ R w.X = a}

theorem nonempty (n : ℕ) : (heights n).Nonempty := by
  obtain ⟨w,h,_⟩ := actual n
  exact ⟨_,w,h.ge,rfl⟩

def seat (n : ℕ) : Position 0 := (show ∃ w : Position 0, n ≤ w.n ∧ R w.X = sInf (heights n)
  from csInf_mem (nonempty n)).choose

def G (n : ℕ) := (seat n).X

theorem valid (n : ℕ) : Path IBLP.D (G n) := (seat n).path.std

theorem spec (n : ℕ) : n ≤ (seat n).n ∧ R (G n) = sInf (heights n) :=
  (show ∃ w : Position 0, n ≤ w.n ∧ R w.X = sInf (heights n)
  from csInf_mem (nonempty n)).choose_spec

theorem least {n : ℕ} (w : Position 0) (h : n ≤ w.n) : R (G n) ≤ R w.X := by
  rw [(spec n).2]
  exact csInf_le (OrderBot.bddBelow _) ⟨w,h,rfl⟩

theorem exact_pay (n : ℕ) : (seat n).n=n := by
  refine le_antisymm (le_of_not_gt ?_) (spec n).1
  intro h
  obtain ⟨w,e,_,_,z⟩ := (seat n).startAt h
  exact z.not_ge (least w e)

theorem increasing : StrictMono (fun n => R (G n)) := by
  intro i j h
  obtain ⟨w,e,_,_,z⟩ := (seat j).startAt (h.trans_le (spec j).1)
  exact (least w e).trans_lt z

theorem bounded (n) : R (G n) ≤ R (expand Q n) ∧ R (expand Q n) < R Q := by
  obtain ⟨w,h,b⟩ := actual n
  exact ⟨(least w h.ge).trans_eq (congrArg R b),(Seed.rolls 0).strict n⟩

theorem first : R (G 0) ≤ R P := by
  have u := (bounded 0).1
  rwa [expand_zero,show Q.dropLast = P by cbv] at u

theorem actual_child (n) : R (G (n+1)) ≤ R (op Q (n+2)) := by
  rw [expand_op (Seed.rolls 0).pos]
  exact (bounded (n+1)).1

theorem local_rules : (Position.geo 0).Local :=
  ⟨Position.reserve 0,Position.switch 0,Position.batch 0,Position.restore 0,Position.retreat 0⟩

theorem full_iff (β : Ordinal.{0}) : (∀ d, ∃ w : Position 0, d ≤ w.n ∧ R w.X < β) ↔ R Q ≤ β := by
  constructor
  · intro h
    rw [← show size Primitive.reading (Tagged.T 1)=R Q from (Joint.pi2_ca 0).1]
    exact upper _ fun q p => (Refutation.strict (local_rules.realize.realize (β:=β) h q) p).le
  intro h d
  exact ⟨seat d,(spec d).1,((bounded d).1.trans_lt (bounded d).2).trans_le h⟩

theorem cofinal : (⨆ n : ℕ, R (G n)) = R Q := by
  apply le_antisymm
  · exact ciSup_le fun i => ((bounded i).1.trans_lt (bounded i).2).le
  apply (full_iff _).mp
  intro d
  exact ⟨seat d,(spec d).1,(increasing (Nat.lt_succ_self d)).trans_le
    (le_ciSup (f:=fun n => R (G n)) Ordinal.bddAbove_of_small (d+1))⟩

/-- Characterization by actual descendants, with no ordinal comparison in the test. -/
theorem reaches {Y : Diagram} (p : Path IBLP.D Y) (k : ℕ) :
    R (G k) ≤ R Y ↔ ∃ w : Position 0, k ≤ w.n ∧ Path Y w.X := by
  constructor
  · exact fun h => ⟨seat k,(spec k).1,TR.order_path p (valid k) h⟩
  rintro ⟨w,h,e⟩
  exact (least w h).trans (Star.down p e)

theorem gap {Y : Diagram} (p : Path IBLP.D Y) :
    R Y < R Q ↔ ∃ k, ∀ w : Position 0, Path Y w.X → w.n < k := by
  rw [←cofinal,lt_ciSup_iff Ordinal.bddAbove_of_small]
  refine exists_congr fun k => ?_
  rw [← not_le,reaches p]
  simp only [not_exists,not_and]
  exact forall_congr' fun w => ⟨fun h t => lt_of_not_ge fun e => h e t,fun h t e => (h e).not_ge t⟩

theorem child_cap (j : ℕ) : ∃ k, ∀ w : Position 0, Path (op Q j) w.X → w.n < k := by
  apply (gap ((TR.seed_path 0).next j ((sound030.ofPath (TR.seed_path 0)).always j))).mp
  exact step_lt (sound030.ofPath (TR.seed_path 0)) ⟨by decide,j,rfl⟩

/-- The entire range of program types is bounded uniformly at once. -/
theorem window (α : Ordinal.{0}) (h : α<R Q) :
    ∃! k : ℕ, α < R (G k) ∧ (∀ j, j < k → R (G j) ≤ α) := by
  have ex : ∃ k, α < R (G k) := by
    rw [←cofinal] at h
    exact (lt_ciSup_iff Ordinal.bddAbove_of_small).mp h
  classical
  refine ⟨Nat.find ex,⟨Nat.find_spec ex,fun j t => le_of_not_gt (Nat.find_min ex t)⟩,?_⟩
  intro j p
  exact le_antisymm (le_of_not_gt fun t => (p.2 _ t).not_gt (Nat.find_spec ex))
    (Nat.find_min' ex p.1)

/-- No such reserve cut can cover all programs for the one-row unguarded scheme. -/
theorem obstruction (k : ℕ) : ∃ q : OmegaY.PTO.Gap.Declared.Order,
    R5IblpHit.Consequence q ∧ R (G k) < q.otp ∧ q.otp < R Q := by
  obtain ⟨q,a,h,r⟩ := R5IblpHit.all_proper (k+2)
  exact ⟨q,a,((increasing (Nat.lt_succ_self _)).trans_le (actual_child k)).trans h,r⟩

#print axioms actual
#print axioms exact_pay
#print axioms increasing
#print axioms first
#print axioms actual_child
#print axioms full_iff
#print axioms cofinal
#print axioms reaches
#print axioms gap
#print axioms child_cap
#print axioms window
#print axioms nonempty
#print axioms valid
#print axioms spec
#print axioms least
#print axioms bounded
#print axioms local_rules
#print axioms obstruction
end
end R5IblpStations
