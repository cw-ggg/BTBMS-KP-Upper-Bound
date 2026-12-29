import R5KPriceRanksPaint
import R5KFullRouteSource
set_option autoImplicit false
noncomputable section
namespace R5KPriceRanks
open Ordinal OmegaY.PTO OmegaY.PTO.Gap R5KFullRoute R5KLowerRestart R5KLowerRestart.Price
open R5KIndexedHost (addLt omegaLt succLt)

local instance priceOrder : IsWellOrder Price (· < ·) := full.1
abbrev OpenPrice := Set.Ioo mark Price.top
abbrev total := @type Price (· < ·) priceOrder
abbrev capacity := type ((· < ·) : OpenPrice → OpenPrice → Prop)
abbrev lev := typein ((· < ·) : OpenPrice → OpenPrice → Prop)

def Single (Q : Declared.Order) := ∃ f : Row Q → Price,
  (∀ x, mark < f x ∧ f x < Price.top) ∧ ∀ {x y}, Prior Q x y → f x < f y

variable {Q P : Declared.Order} {n : ℕ}
theorem single_iff : Single Q ↔ Q.otp ≤ capacity := by
  letI := Q.wo
  constructor
  · obtain h := Q.wo
    rintro ⟨f,b,m⟩
    let g (x) : OpenPrice := ⟨f x,b x⟩
    exact (RelEmbedding.ofMonotone (r:=Prior Q) (s:=(· < ·)) g (fun _ _ l => m l)).ordinal_type_le
  intro h
  obtain ⟨e⟩ := type_le_iff'.mp h
  exact ⟨fun x => (e x).val,fun x => (e x).property,fun l => e.map_rel_iff.mpr l⟩

theorem Single.handles (h : Single Q) : Handles Q := by
  obtain ⟨f,b,m⟩ := h
  exact R5KLiveKeys.handles f b @m

theorem unary_lt : mu 1 1 < OneY.PairPTO.alpha :=
  ((mu_strict 1 (by decide : 1 < 1+1)).trans_le ((scale_lub 1).1 ⟨1,rfl⟩)).trans_eq Unary.unary_scale

theorem smaller : capacity < total := by
  let g (p : OpenPrice) : {x : Price // x < Price.top} := ⟨p.val,p.property.2⟩
  let r := Subrel ((· < ·) : Price → Price → Prop) (· < Price.top)
  exact ((RelEmbedding.ofMonotone (r:=(· < ·)) (s:=r) g (fun _ _ l => l)).ordinal_type_le.trans_eq
    (type_subrel _ Price.top)).trans_lt (typein_lt_type _ _)

theorem all_lt : total < OneY.PairPTO.alpha := (full.2 _).trans_lt unary_lt
theorem cap_lt : capacity < OneY.PairPTO.alpha := smaller.trans all_lt

def tier (n : ℕ) : OpenPrice := ⟨rung n,R5KLowerGap.between n⟩

theorem tier_mono : StrictMono tier := fun _ _ l => R5KLowerGap.prices l

open R5KLowerRestart.Inner R5KVarySeed

theorem top_read (k : ℕ) : Inner.print k (root k) = Price.top.key := by
  simp [Inner.print,root,letter]
  rfl

theorem kick {k : ℕ} {Y : Word} (s : Step (root k) Y) : ∃ n, Inner.print k Y ≤ R5KLowerGap.J n := by
  generalize h : root k = U at s
  cases s with
  | @act D R V op =>
    obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp (show [[]] ++ [[(0,k+5)]] = _ from h)
    generalize e : [(0,k+5)] = T at op
    cases op with
    | drop _ l => simp at l
    | @cut P R c a b n hc lt =>
      cases P with
      | cons x P => simp at e
      | nil =>
        simp at e
        obtain ⟨⟨rfl,rfl⟩,rfl⟩ := e
        rcases (show b ≤ k+4 by omega).lt_or_eq with l|rfl
        · obtain ⟨t,G,j⟩ := first (D:=[[]]) (P:=[]) (c:=0) (b:=b) (n:=n)
          refine ⟨0,?_⟩
          rw [j,← ladder_key k]
          exact (R5KLiveKeys.head_lt k (W:=[[]]) (by decide) l 0 t [] G []).le
        refine ⟨n,?_⟩
        rw [← ladder_key k]
        exact le_of_eq (congrArg (Inner.print k) (by
          simp [ladder,blocks,push,QB.shift,List.map_eq_flatMap]))

theorem cofinal (p : OpenPrice) : ∃ n, p < tier n := by
  obtain ⟨k,g⟩ := p.val.gen
  obtain ⟨D,h,e⟩ := normalize g
  have l : Inner.print k D < Inner.print k (root k) := by rw [e,top_read]; exact p.property.2
  have q := route h
  generalize eq : root k = U at q
  rw [eq] at l
  cases q with
  | nil => exact (lt_irrefl _ l).elim
  | @cons U Y D s q =>
    subst U
    obtain ⟨n,b⟩ := kick s
    have le : Inner.print k D ≤ Inner.print k Y := by
      clear * - k q
      induction q with
      | nil => exact le_rfl
      | cons e _ ih => exact ih.trans (e.lt k).le
    exact ⟨n+1,((e.symm.trans_le le).trans b).trans_lt (R5KLowerGap.prices (Nat.lt_succ_self n))⟩

theorem exact_lub : IsLUB (Set.range (fun n => lev (tier n))) capacity := by
  constructor
  · rintro _ ⟨i,rfl⟩; exact (typein_lt_type _ _).le
  intro b high
  by_contra! l
  obtain ⟨p,e⟩ := typein_surj _ l
  obtain ⟨i,h⟩ := cofinal p
  exact ((typein_lt_typein _).mpr h).not_ge ((high ⟨i,rfl⟩).trans_eq e.symm)

theorem unbounded : omega0 ≤ capacity := by
  apply le_of_forall_lt
  intro a l
  obtain ⟨n,rfl⟩ := lt_omega0.mp l
  have mono : StrictMono (fun i => lev (tier i)) := fun _ _ h => (typein_lt_typein _).mpr (tier_mono h)
  suffices h : (n : Ordinal.{0}) ≤ lev (tier n) from h.trans_lt (typein_lt_type _ _)
  clear l
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact Order.succ_le_iff.mpr (ih.trans_lt (mono (Nat.lt_succ_self _)))
end R5KPriceRanks
