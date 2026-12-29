import R5KLogicSupport

namespace R5KLogic
open OneY.PairPTO OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin GapStudy.Separation
namespace N
variable {α β : Type}

theorem small_bin_iff {a : Bool} {A B : N α} :
    (bin a A B).SmallN ↔ A.SmallN ∧ B.SmallN := by
  constructor
  · intro h; cases h with | bin l r => exact ⟨l,r⟩
  exact fun h => .bin h.1 h.2

theorem small_quant_iff {a : Bool} {A : N (Option α)} : (quant a A).SmallN ↔
    ∃ x P, A = bin a (atom a false none (some x)) P ∧ P.SmallN := by
  constructor
  · intro h; cases h with | guard m => exact ⟨_,_,rfl,m⟩
  rintro ⟨_,_,rfl,m⟩
  exact .guard m

theorem small_map_iff (A : N α) (f : α → β) : (A.map f).SmallN ↔ A.SmallN := by
  refine ⟨?_,fun h => h.map f⟩
  induction A generalizing β with
  | atom => exact fun _ => .atom
  | bin s A B ih jh =>
    rw [map,small_bin_iff]
    exact fun h => .bin (ih _ h.1) (jh _ h.2)
  | quant s A ih =>
    rw [map,small_quant_iff]
    rintro ⟨x,P,eqn,t⟩
    have k := ih (Option.map f)
    rw [eqn] at k
    have small := k (.bin .atom t)
    cases A with
    | bin a left right =>
      have m := (small_bin_iff.mp small).2
      cases left with
      | atom b e u v =>
        cases u <;> cases v <;> simp [map] at eqn
        rcases eqn with ⟨rfl,⟨rfl,rfl,_⟩,_⟩
        exact .guard m
      | _ => simp [map] at eqn
    | _ => simp [map] at eqn

theorem small_dual_iff (A : N α) : A.dual.SmallN ↔ A.SmallN :=
  ⟨fun h => by simpa only [dual_dual] using h.dual,fun h => h.dual⟩

open Classical in
noncomputable def rank : {α : Type} → N α → ℕ
  | _, .atom .. => 0
  | _, .bin b p q => if (bin b p q).SmallN then 0 else max p.rank q.rank + 1
  | _, .quant b p => if (quant b p).SmallN then 0 else p.rank + 1

@[simp] theorem rank_zero (A : N α) : A.rank = 0 ↔ A.SmallN := by
  cases A with
  | atom => exact ⟨fun _ => .atom,fun _ => rfl⟩
  | _ => rw [rank]; split <;> simp_all

theorem rank_le (A : N α) : A.rank ≤ A.depth := by
  induction A with
  | atom => exact le_rfl
  | _ => rw [rank,depth]; split <;> omega

@[simp] theorem rank_dual (A : N α) : A.dual.rank = A.rank := by
  induction A with
  | atom => rfl
  | bin b p q ih jh =>
    have e := small_dual_iff (bin b p q)
    rw [dual] at e ⊢
    rw [rank,rank,ih,jh]
    split <;> split <;> tauto
  | quant b p ih =>
    have e := small_dual_iff (quant b p)
    rw [dual] at e ⊢
    rw [rank,rank,ih]
    split <;> split <;> tauto

@[simp] theorem rank_map (f : α → β) (A : N α) : (A.map f).rank = A.rank := by
  induction A generalizing β with
  | atom => rfl
  | bin b p q ih jh =>
    have e := small_map_iff (bin b p q) f
    rw [map] at e ⊢
    rw [rank,rank,ih,jh]
    split <;> split <;> tauto
  | quant b p ih =>
    have e := small_map_iff (quant b p) f
    rw [map] at e ⊢
    rw [rank,rank,ih]
    split <;> split <;> tauto

@[simp] theorem rank_inst (P : N (Option α)) (a : α) : (P.inst a).rank = P.rank :=
  rank_map _ _

theorem rank_one (A : N α) (r : A.rank = 1) :
    ∃ (b : Bool) (P : N (Option α)), A = quant b P ∧ P.SmallN := by
  cases A with
  | atom => cases r
  | bin b p q =>
    rw [rank] at r
    split at r
    · cases r
    rename_i h
    exact (h (.bin ((rank_zero _).mp (by omega)) ((rank_zero _).mp (by omega)))).elim
  | quant b p =>
    rw [rank] at r
    split at r
    · cases r
    exact ⟨b,p,rfl,(rank_zero _).mp (by omega)⟩
end N

theorem goal_rank (Q : Declared.Order) : (goal Q).rank = 1 := by
  obtain ⟨p,e,t⟩ := goal_form Q
  have empty := goal_closed Q
  rw [e] at empty ⊢
  rw [N.rank]
  split
  · rename_i k
    obtain ⟨x,u,rfl,_⟩ := N.small_quant_iff.mp k
    have h : x ∈ (N.quant true (.bin true (.atom true false none (some x)) u)).params := by
      rw [N.mem_quant]; simp [N.params]
    rw [empty] at h
    cases h
  rw [(N.rank_zero _).mpr t]

namespace Tree
open OneY.PairPTO.ACA.Second
variable {F : Set Formula} {α : Type} {w c : α} {Γ : List (N α)}

/-- All cuts in the actual tree, including cuts expanding truth tables. -/
noncomputable def Below (m : ℕ) : {α : Type} → {w c : α} → {Γ : List (N α)} → Tree F w c Γ → Prop
  | _,_,_,_, .weak _ p | _,_,_,_, .left p | _,_,_,_, .right p | _,_,_,_, .ex _ p
  | _,_,_,_, .all p => Below m p
  | _,_,_,_, .both p q => Below m p ∧ Below m q
  | _,_,_,_, .cut A p q => A.rank < m ∧ Below m p ∧ Below m q
  | _,_,_,_, _ => True

theorem below_of_cuts (d : Tree F w c Γ) (m : ℕ) (h : d.cuts < m) : d.Below m := by
  induction d with
  | cut A _ _ ih jh =>
    rw [cuts] at h
    exact ⟨A.rank_le.trans_lt (by omega),ih (by omega),jh (by omega)⟩
  | both _ _ ih jh =>
    rw [cuts] at h
    exact ⟨ih (by omega),jh (by omega)⟩
  | weak _ _ ih | left _ ih | right _ ih | ex _ _ ih | all _ ih => exact ih h
  | _ => trivial

theorem budget_covers (d : Tree F w c Γ) : d.Below d.budget :=
  d.below_of_cuts _ d.bounds.2.2
end Tree
end R5KLogic
