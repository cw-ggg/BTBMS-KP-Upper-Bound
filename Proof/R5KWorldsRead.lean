import R5KWorldsNumber
import R5KTripleSeed

/-! Read a minimum in the arbitrary predicate, lower the endpoint, then
adjoin a number at the old rank. All three final uses retain their budget. -/
set_option autoImplicit false
namespace R5KWorlds
open R5KTriple R5KCollapse QB QB.History OmegaY.PTO.Gap
variable {n : ℕ} {P : Route n}

theorem moves (fair : P.Fair) : Moves P where
  fair := fair
  reflect := R5KTriple.reflect fair
  triple := by
    intro w c q r h e _ closed leg high lt I
    exact R5KTriple.triple fair h e (List.lex_trans (linear P.Name).row_trans high lt) leg closed lt I

namespace NumF
variable {ρ : ℕ → Ordinal.{0}} {o : IsWellOrder P.Name (· < ·)}
  {L k j : ℕ} {w : World P} {Q : Declared.Order}

def least (Q : Declared.Order) (j : ℕ) : NumF :=
  .all 1 fun y => .imp (.num y) (.test (¬ Q.full.lt y j))

def excludes (Q : Declared.Order) (j : ℕ) : NumF :=
  .imp (.num j) (.imp (least Q j) (.test False))

def noneLeast (Q : Declared.Order) : NumF := .all 4 (excludes Q)

theorem drop (m : Moves P) (l : Lose ρ (index o) w) (p : PaidAt L (k+1) w) :
    ∃ v f, Down ρ o L k w v f ∧ v.d < w.d ∧ v.A = w.A := by
  obtain ⟨c,h,e⟩ := p
  have b := budget (P := P) L k
  obtain ⟨v,f,z,x,r⟩ := m.triple h e b.upper b.lower b.valid b.high b.lt ∅
  exact ⟨v,f,⟨r.toKeep,r.lose (increasing o).monotone l,r.pay⟩,shortened r.future,r.same⟩

theorem impossible (m : Moves P) (len : 2 ≤ L) (l : Lose (rank Q) (index o) w)
    (p : PaidAt L (k+4) w) (u : H (rank Q) o w true (.num j)) (a : H (rank Q) o w true (least Q j)) :
    False := by
  have mem : j ∈ w.A := Syntax.member m l u (hi _ _) (fun _ => rfl)
  obtain ⟨v,_,d,lower,_⟩ := drop m l p
  obtain ⟨y,lt,e⟩ := predecessor Q (l j mem)
  have loss := add_lose (i := y) d.lose ((increasing o lower).trans_eq e.symm)
  have kept := (carry d a len).add_number y
  have pay : PaidAt L (k+3) (add v y) := d.pay
  obtain ⟨_,_,b,i⟩ := use_all m loss pay kept y le_rfl (by omega)
  obtain ⟨_,_,c,uy⟩ := accept m b.lose b.pay (b.nums (show y ∈ (add v y).A from Finset.mem_insert_self ..))
  obtain ⟨_,_,s,t⟩ := use_imp m c.lose c.pay (carry c i (show 1 ≤ L by omega)) uy
    (show 1 ≤ L by omega)
  exact truth m s.lose t lt

theorem no_negative (m : Moves P) (len : 5 ≤ L) (l : Lose (rank Q) (index o) w)
    (p : PaidAt L (k+7) w) (neg : H (rank Q) o w false (noneLeast Q)) : False := by
  obtain ⟨_,_,a,j,i⟩ := split_all m l p neg len
  obtain ⟨_,_,b,u,i'⟩ := split_imp m a.lose a.pay i (show 4 ≤ L by omega)
  obtain ⟨_,_,c,t,_⟩ := split_imp m b.lose b.pay i' (show 3 ≤ L by omega)
  exact impossible m (by omega) c.lose c.pay (carry c u (Nat.zero_le _)) t

theorem weaken (m : Moves P) {i : ℕ} (l : i ≤ k) (p : PaidAt L k w) : PaidAt L i w := by
  rcases l.lt_or_eq with h|rfl
  · obtain ⟨x,hx,e⟩ := p
    exact ⟨x,hx,e.lower m.fair ⟨_,.nil⟩ (cheaper_Z (by unfold bank; omega))
      (fun _ r => (invisible_Z _ _ r).elim)⟩
  exact p

theorem counterexample (m : Moves P) (len : 5 ≤ L) (l : Lose (rank Q) (index o) w)
    (p : PaidAt L (k+9) w) (i : ℕ) (mem : i ∈ w.A) :
    ∃ v, Lose (rank Q) (index o) v ∧ PaidAt L k v ∧ H (rank Q) o v true (.num i) ∧
      H (rank Q) o v true (noneLeast Q) := by
  obtain ⟨_,_,a,h⟩ := accept m l p mem
  obtain ⟨v,_,b,or⟩ := decide (a := noneLeast Q) m a.lose a.pay len
  rcases or with no|yes
  · exact (no_negative m len b.lose b.pay no).elim
  exact ⟨v,b.lose,weaken m (by omega) b.pay,carry b h (Nat.zero_le _),yes⟩

theorem paid_start (L k : ℕ) : let P := FairRun.route (bank L (k+9)+2)
    ∃ p v : P.Name, ∃ lt : p < v, ∀ i, PaidAt L (k+9) (start lt i) := by
  obtain ⟨p,v,l,_,paid⟩ := seed (bank L (k+9))
  exact ⟨p,v,l,fun i => start_pay l i (paid _ ⟨_,.nil⟩ (invisible_Z _) (cheaper_Z (Nat.lt_succ_self _)))⟩

#print axioms counterexample
#print axioms paid_start
end NumF
end R5KWorlds
