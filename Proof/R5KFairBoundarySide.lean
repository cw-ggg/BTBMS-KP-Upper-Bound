import R5KFairBoundaryShape

/-! One component alone determines the whole open interval, even when
which component wins at a finite price varies. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairBoundary
open R5KLowerGap R5KWorlds R5KFairCheckpoint Ordinal OmegaY.PTO.Gap
open R5KFairLevels (O)
open R5KFairCompile (OrderD)
open R5KFairSpan (Charged tower)
variable {o : OrderD} {Q : Declared.Order} {α δ : O} {μ : ℕ → O}

def NewBelow (o : OrderD) (δ : O) := ∀ Q i, rank Q i < δ → ∃ n, ¬Charge o n Q i
def OldBelow (o : OrderD) (δ : O) := ∀ Q i, rank Q i < δ → ∃ n, ¬Charged o n Q i

theorem oneSide (h : ∀ Q i, rank Q i < δ → ¬Both o Q i) : NewBelow o δ ∨ OldBelow o δ := by
  by_cases g : NewBelow o δ
  · exact .inl g
  unfold NewBelow at g
  push Not at g
  obtain ⟨P,j,k,a⟩ := g
  right
  intro Q i l
  by_contra! b
  rcases le_total (rank Q i) (rank P j) with r|r
  · exact h P j k fun n => ⟨a n,(b n).above r⟩
  exact h Q i l fun n => ⟨(a n).above r,b n⟩

theorem cofinal_iff : Cofinal o ↔ NewBelow o target ∨ OldBelow o target := by
  refine ⟨fun h => oneSide fun _ _ l => excludes (h _ l) le_rfl,?_⟩
  intro h x l
  obtain ⟨Q,i,p,e⟩ := sourceAt l
  rw [← e]
  apply fromSource p
  intro b
  rcases h with h|h
  · obtain ⟨n,z⟩ := h Q i (e.trans_lt l); exact z (b n).1
  obtain ⟨n,z⟩ := h Q i (e.trans_lt l); exact z (b n).2

abbrev exponent := tower 3 (mass * omega0)

theorem strongShape (a : Boundary o μ) (g : NewBelow o (peak μ)) :
    ∃ ξ : O, 0 < ξ ∧ peak μ = omega0 ^ (exponent * ξ) := by
  have pos : 0 < exponent := opow_pos _ omega0_pos
  apply a.toPrices.factor pos a.high
  intro x h
  obtain ⟨Q,i,p,e⟩ := sourceAt (h.trans a.low)
  obtain ⟨n,z⟩ := g Q i (e.trans_lt h)
  have test : CheckPoint o n x := ⟨Q,i,p,e.ge,z⟩
  refine (mul_le_mul_left (Order.lt_succ x).le _).trans ?_
  by_contra! lt
  exact (lt_irrefl _ ((a.reached _).mp (.inl ⟨n,x,test,lt⟩)))

theorem alternatives (a : Boundary o μ) :
    (NewBelow o (peak μ) ∧ ∃ ξ : O, 0 < ξ ∧ peak μ = omega0 ^ (exponent * ξ)) ∨
    (OldBelow o (peak μ) ∧ ∀ Q, R5KFairSpan.Persistent o Q ↔ peak μ ≤ Q.otp) := by
  by_cases g : NewBelow o (peak μ)
  · exact .inl ⟨g,strongShape a g⟩
  have old := (oneSide (o:=o) (δ:=peak μ) fun P j l b => l.not_ge
    ((a.toPrices.both P j).mp b)).resolve_left g
  right
  refine ⟨old,fun Q => ⟨?_,?_⟩⟩
  · intro h
    by_contra! l
    obtain ⟨P,i,_,e⟩ := sourceAt ((a.toPrices.pad l).trans a.low)
    obtain ⟨n,k⟩ := old P i (e.trans_lt (a.toPrices.pad l))
    obtain ⟨j,c⟩ := h n
    letI := Q.full.wo
    exact k (c.above ((typein_lt_type Q.full.lt j).le.trans_eq e.symm))
  intro h n
  obtain ⟨i,c⟩ := (a.toPrices.lasts Q).mpr h n
  exact ⟨i,c.2⟩

#print axioms cofinal_iff
#print axioms alternatives
end R5KFairBoundary
