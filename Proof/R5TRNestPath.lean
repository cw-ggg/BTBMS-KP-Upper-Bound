import R5TRNestBase
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 3000
namespace R5TRNest
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Sentence GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRRegistration
open Primrec (fst snd const)
open R4Validity (enc)
open TBMS.Native (Expr)
noncomputable section
open BTBMS BTBMS.Scan

variable {E : Forest} {D : ℕ → Addr} {L : ℕ}

def Good (E : Forest) (D : ℕ → Addr) (i : ℕ) :=
  answer (enc E) (D (i+1)) = some (number (D i) + 1) ∧
  resolve (D (i+1)) (number (D i)) = some (D i)

theorem res {a b : Addr} {k : ℕ} : resolve a k = some b ↔
    (address a).resolve 0 k = some (address b) := by
  constructor
  · intro h
    obtain ⟨c,r,rfl⟩ := Option.map_eq_some_iff.mp h
    exact r
  intro h; exact Option.map_eq_some_iff.mpr ⟨_,h,rfl⟩

def AtLog (D : ℕ → Addr) (L p : ℕ) := ∃ i, i < L ∧ p = number (D i) ∧
  resolve (D L) p = some (D i)

/-- Every actual edge along the reduced path consumes exactly one link of
the same log. A closed bottom cannot send another edge. -/
theorem oneEdge (z : answer (enc E) (D 0) = none) (chain : ∀ i, i < L → Good E D i)
    {p q : ℕ} (a : AtLog D L p) (e : Edge E (actualKeys E) (address (D L)) bare p q) :
    AtLog D L q := by
  obtain ⟨i,t,rfl,g⟩ := a
  have atP := res.mp g
  obtain ⟨o,h,r⟩ := e
  rw [atP] at h
  cases h
  have y : answer (enc E) (D i) = some (q+1) := by rw [answer_eq,r]; rfl
  cases i with
  | zero => rw [z] at y; contradiction
  | succ i =>
    obtain ⟨v,u⟩ := chain i (by omega)
    have eq := Nat.succ.inj (Option.some.inj (y.symm.trans v))
    subst q
    have l := ColAddr.resolve_lt (res.mp u)
    refine ⟨i,by omega,rfl,res.mpr ?_⟩
    rw [←ColAddr.resolve_of_resolve_lt atP l]
    exact res.mp u

theorem follow (z : answer (enc E) (D 0) = none) (chain : ∀ i, i < L → Good E D i)
    {p q : ℕ} (a : AtLog D L p) (e : Scan.Path E (actualKeys E) (address (D L)) bare p q) :
    AtLog D L q := by
  induction e with
  | refl => exact a
  | tail _ e ih => exact oneEdge z chain ih e

theorem first (z : answer (enc E) (D 0) = none) (chain : ∀ i, i < L → Good E D i)
    {p : ℕ} (h : answer (enc E) (D L) = some (p+1)) : AtLog D L p := by
  cases L with
  | zero => rw [z] at h; contradiction
  | succ i =>
    obtain ⟨v,u⟩ := chain i (Nat.lt_succ_self i)
    obtain rfl := Nat.succ.inj (Option.some.inj (h.symm.trans v))
    exact ⟨i,Nat.lt_succ_self i,rfl,u⟩

theorem afterCut (v : InL E) (z : answer (enc E) (D 0) = none) (chain : ∀ i, i < L → Good E D i)
    {l : BTBMS.Column} (col : E.colAt (address (D L)) = some l) {j p : ℕ} {H : Forest}
    (s : skip (R4Validity.col l) ≤ j) (h : l[j]? = some (p,H)) : AtLog D L p := by
  induction j generalizing p H
  all_goals
    rcases s.eq_or_lt with e | e
    · apply first z chain
      simp only [answer,column_enc,col,Option.map_some,Option.bind_some,cut_drop,List.head?_drop,
        R4Validity.entries,e,List.getElem?_map,h]; rfl
  · exact (Nat.not_lt_zero _ e).elim
  rename_i j ih
  have jlt := (List.getElem?_eq_some_iff.mp h).choose
  obtain ⟨p',H',a⟩ : ∃ u K, l[j]? = some (u,K) :=
    ⟨_,_,List.getElem?_eq_getElem (show j < l.length by omega)⟩
  exact follow z chain (ih (Nat.le_of_lt_succ e) a) (adjacent v col a h)

theorem native (v : InL E) (z : answer (enc E) (D 0) = none) (chain : ∀ i, i < L → Good E D i)
    {j k : ℕ} {H : Expr} (s : slot (enc E) (D L,j+1) = some (k,H)) :
    ∃ i, i < L ∧ k = number (D i) + 1 ∧ resolve (D L) (number (D i)) = some (D i) := by
  rw [slot_enc,Option.map_eq_some_iff] at s
  obtain ⟨⟨p,K⟩,a,b⟩ := s
  obtain ⟨l,c,h⟩ := Tree.colAt_of_entryAt a
  have u : skip (R4Validity.col l) ≤ j+1 := by unfold skip; split <;> omega
  obtain ⟨i,t,rfl,g⟩ := afterCut v z chain c u h
  exact ⟨_,t,(congrArg Prod.fst b).symm,g⟩
end
end R5TRNest
