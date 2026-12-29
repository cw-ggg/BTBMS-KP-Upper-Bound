import R5KWorldsRules

/-! The number fragment of the public language. A universal records a depth
bound for its instances. Each use of an instance checks that bound. -/
set_option autoImplicit false
namespace R5KWorlds
open R5KTriple R5KCollapse QB QB.History
variable {n : ℕ} {P : Route n}

theorem cheaper_Z {X : Type} [LinearOrder X] {a b : ℕ} (lt : a < b) :
    Cheaper (X := X) (Z a) (Z b) := by
  induction b with
  | zero => omega
  | succ b ih =>
    have e : (Z (b+1) : Word X) = Z b ++ [⟨some (b+1),.pos 0⟩] := by
      unfold Z; rw [List.range_succ (n := b+1),List.map_append,List.map_singleton]
    have t : Cheaper (X := X) (Z b) (Z (b+1)) := by
      rw [e]; simpa using (lex_prefix (Z b) (show Below ((· < ·) : X → X → Prop) [] [⟨some (b+1),.pos 0⟩] from .nil))
    rcases Nat.lt_succ_iff.mp lt |>.lt_or_eq with l|rfl
    · exact List.lex_trans (linear X).row_trans (ih l) t
    exact t

inductive NumF where
  | test (p : Prop)
  | num (i : ℕ)
  | imp (a b : NumF)
  | all (k : ℕ) (body : ℕ → NumF)

namespace NumF

noncomputable def depth : NumF → ℕ :=
  NumF.rec (motive := fun _ => ℕ) (fun _ => 0) (fun _ => 0)
    (fun _ _ i j => max i j + 1) (fun k _ _ => k + 1)

noncomputable def cost (b : Bool) (a : NumF) := 2*a.depth + if b then 1 else 2

noncomputable def book (P : Route n) : Syntax P NumF where
  view
    | .test p => .test p
    | .num i => .member i
    | .imp a b => .imp a b
    | .all _ A => .all (fun _ t => ∃ i, t = A i)
  support _ := ∅
  move _ t := t
  price b a := Z (cost b a)
  identity _ := rfl
  twice _ _ _ := rfl
  image _ _ := Finset.empty_subset _
  reprice f _ _ := ((show Closed (X := P.Name) (Z _) from invisible_Z _).rename_eq f).symm
  visible _ _ _ h := (invisible_Z _ _ h).elim

def bank (L k : ℕ) := 2*L + 3 + k

def PaidAt (L k : ℕ) (w : World P) := Pay w (Z (bank L k))

abbrev H (ρ : ℕ → Ordinal.{0}) (o : IsWellOrder P.Name (· < ·)) := (book P).Holds ρ o

variable {ρ : ℕ → Ordinal.{0}} {o : IsWellOrder P.Name (· < ·)}
  {L k : ℕ} {a b : NumF} {w v : World P} {s : Bool}

theorem budget (L k : ℕ) : Budget (P := P) (Z (bank L (k+1))) (Z (bank L k)) :=
  ⟨invisible_Z _,invisible_Z _,⟨_,.nil⟩,cheaper_Z (by unfold bank; omega),
   cheaper_Z (by unfold bank; omega)⟩

theorem hi (s : Bool) (a : NumF) : Cheaper (Z 0) ((book P).price s a) :=
  cheaper_Z (b := cost s a) (by unfold cost; split <;> omega)

theorem low (s : Bool) (k : ℕ) (d : a.depth ≤ L) :
    Cheaper ((book P).price s a) (Z (bank L k)) :=
  cheaper_Z (a := cost s a) (by unfold cost bank; split <;> omega)

theorem sign (a : NumF) : Cheaper ((book P).price true a) ((book P).price false a) :=
  cheaper_Z (a := cost true a) (b := cost false a) (by simp [cost])

theorem cap (k : ℕ) (d : a.depth ≤ L) : Syntax.Cost (book P) a (Z (bank L k)) :=
  ⟨⟨_,.nil⟩,low true k d,hi false a,sign a,low false k d⟩

theorem child (s : Bool) (l : a.depth < b.depth) :
    Cheaper ((book P).price s a) ((book P).price true b) :=
  cheaper_Z (a := cost s a) (b := cost true b) (by unfold cost; split <;> simp <;> omega)

abbrev Down (ρ : ℕ → Ordinal.{0}) (o : IsWellOrder P.Name (· < ·)) (L k : ℕ)
    (w v : World P) (f : P.Name → P.Name) :=
  Syntax.Next ρ o w v (Z (bank L (k+1))) (Z (bank L k)) f

theorem carry {f} (h : Down ρ o L k w v f) (x : H ρ o w s a) (d : a.depth ≤ L) :
    H ρ o v s a := x.carry h.toKeep (low s _ d)

theorem decide (m : Moves P) (l : Lose ρ (index o) w) (p : PaidAt L (k+1) w)
    (d : a.depth ≤ L) : ∃ v f, Down ρ o L k w v f ∧ (H ρ o v false a ∨ H ρ o v true a) :=
  Syntax.decide_tag m l p (budget L k) (B := book P) (t := a) (Finset.empty_subset _) ⟨_,.nil⟩
    (low _ _ d)

theorem conflict (m : Moves P) (l : Lose ρ (index o) w) (x : H ρ o w true a)
    (y : H ρ o w false a) : False := Syntax.conflict m l x y (hi _ _) (sign _)

theorem accept (m : Moves P) (l : Lose ρ (index o) w) (p : PaidAt L (k+1) w)
    {i : ℕ} (h : i ∈ w.A) : ∃ v f, Down ρ o L k w v f ∧ H ρ o v true (.num i) := by
  obtain ⟨v,f,k,p,a⟩ := Syntax.attempt (B := book P) (t := .num i) (b := true) m l p
    (budget L k) (Finset.empty_subset _) ⟨_,.nil⟩ (low true _ (Nat.zero_le _))
  rcases a with ⟨bad,h'⟩|a
  · exact ⟨v,f,⟨k,bad,p⟩,h'⟩
  exact (a (k.nums h)).elim

theorem split_imp (m : Moves P) (l : Lose ρ (index o) w) (p : PaidAt L (k+1) w)
    (h : H ρ o w false (.imp a b)) (d : (imp a b).depth ≤ L) :
    ∃ v f, Down ρ o L k w v f ∧ H ρ o v true a ∧ H ρ o v false b :=
  Syntax.neg_imp (a := a) (u := b) m l p (budget L k) h (cap k d) (fun _ => rfl)

theorem split_all {j : ℕ} {A : ℕ → NumF} (m : Moves P) (l : Lose ρ (index o) w)
    (p : PaidAt L (k+1) w) (h : H ρ o w false (.all j A)) (d : j+1 ≤ L) :
    ∃ v f, Down ρ o L k w v f ∧ ∃ i, H ρ o v false (A i) := by
  obtain ⟨v,f,e,_,⟨i,rfl⟩,r⟩ := Syntax.neg_all (acts := fun _ _ t => ∃ i, t = A i)
    m l p (budget L k) h (cap k d) (fun _ => rfl)
  exact ⟨v,f,e,i,r⟩

theorem use_all {j : ℕ} {A : ℕ → NumF} (m : Moves P) (l : Lose ρ (index o) w)
    (p : PaidAt L (k+1) w) (x : H ρ o w true (.all j A)) (i : ℕ) (d : (A i).depth ≤ j)
    (e : j ≤ L) : ∃ v f, Down ρ o L k w v f ∧ H ρ o v true (A i) := by
  obtain ⟨v,f,h,or⟩ := decide m l p (d.trans e)
  rcases or with y|y
  · have low' : Cheaper ((book P).price true (.all j A)) (Z (bank L (k+1))) :=
      cheaper_Z (a := cost true (.all j A)) (by simp [cost,depth,bank]; omega)
    exact (Syntax.against_all m h.lose (x.carry h.toKeep low') (hi _ _) y
      (child _ (Nat.lt_succ_of_le d)) (fun _ _ _ => ⟨_,rfl,i,rfl⟩)).elim
  exact ⟨v,f,h,y⟩

theorem against_imp (m : Moves P) (l : Lose ρ (index o) w) (h : H ρ o w true (.imp a b))
    (x : H ρ o w true a) (y : H ρ o w false b) : False :=
  Syntax.against_imp m l h (hi _ _) x y
    (child _ (Nat.lt_succ_of_le (le_max_left ..)))
    (child _ (Nat.lt_succ_of_le (le_max_right ..))) (fun _ => rfl)

theorem use_imp (m : Moves P) (l : Lose ρ (index o) w) (p : PaidAt L (k+1) w)
    (h : H ρ o w true (.imp a b)) (x : H ρ o w true a) (d : (imp a b).depth ≤ L) :
    ∃ v f, Down ρ o L k w v f ∧ H ρ o v true b := by
  change max a.depth b.depth + 1 ≤ L at d
  obtain ⟨v,f,e,or⟩ := decide (a := b) m l p (by omega)
  rcases or with y|y
  · exact (against_imp m e.lose (carry e h d) (carry e x (by omega)) y).elim
  exact ⟨v,f,e,y⟩

theorem truth (m : Moves P) (l : Lose ρ (index o) w) {p : Prop} (a : H ρ o w true (.test p)) : p := by
  obtain ⟨_,_,_,_,lv,d⟩ := Syntax.expose m l a (hi _ _)
  exact (show p ∨ ¬Lose ρ (index o) _ from d).resolve_right (not_not.mpr lv)

#print axioms use_imp
#print axioms use_all
end NumF
end R5KWorlds
