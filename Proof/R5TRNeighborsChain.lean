import R5TRNeighborsWeak
import R5TRNestLog
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5TRNeighbors.Native
open BTBMS BTBMS.Scan R5TRTrack R5TRNest
open R4Validity (enc)
variable {E : Forest} {c : ColAddr} {l : Column} {j k p : ℕ} {H : Forest}
  {D : ℕ → Addr} {L : ℕ}

abbrev site (D : ℕ → Addr) (L j : ℕ) : EntryAddr := ⟨address (D L),j⟩

theorem floorAt {e : EntryAddr} (v : InL E) (inc : e.Contains c) (col : E.colAt c = some l)
    (g : l[0]? = some (p,H)) : e.col.num 0 ≤ p := by
  obtain ⟨u,w⟩ := inc
  have base (d : EntryAddr) (h : c.path = d.heightPath) (le : e.col.num 0 ≤ d.col.num 0) :
      e.col.num 0 ≤ p := by
    have eq : c = atCol d c.col := by rw [atCol,←h]
    rw [eq] at col
    obtain ⟨q,F,rest,rfl,b⟩ := Closure.condI_col_D7 v.2.1 col
    cases g
    exact le.trans b
  cases u using List.reverseRecOn with
  | nil => exact base e (by simpa using w.symm) le_rfl
  | append_singleton u z =>
    let d : EntryAddr := ⟨⟨e.heightPath ++ u,z.1⟩,z.2⟩
    have inside : e.Contains d.col := List.prefix_append ..
    exact base d (by rw [←w,←List.append_assoc]; rfl) (ColAddr.resolve_lt (EntryAddr.resolve_host inside)).le

def Traced (D : ℕ → Addr) (L p : ℕ) := number (D L) ≤ p ∨ AtLog D L p

theorem support (v : InL E) (z : answer (enc E) (D 0) = none) (chain : ∀ i, i < L → Good E D i)
    (inc : (site D L j).Contains c) (col : E.colAt c = some l) (g : l[k]? = some (p,H)) :
    Traced D L p := by
  suffices ∀ t, c.num 0 < t → Traced D L p from this _ (Nat.lt_succ_self _)
  intro t
  induction t generalizing c l k p H with
  | zero => intro h; omega
  | succ t ih =>
    intro bound
    induction k generalizing p H with
    | zero => exact .inl (floorAt v inc col g)
    | succ k prior =>
      have m := (List.getElem?_eq_some_iff.mp g).choose
      obtain ⟨p',K,a⟩ : ∃ u J, l[k]? = some (u,J) := ⟨_,_,List.getElem?_eq_getElem (by omega)⟩
      have fp := prior a
      have route := adjacent v col a g
      clear g
      induction route with
      | refl => exact fp
      | @tail x y _ edge old =>
        obtain ⟨o,h,r⟩ := edge
        have host := EntryAddr.resolve_host inc
        rcases lt_trichotomy x (number (D L)) with small|rfl|large
        · refine .inr (oneEdge z chain (old.resolve_left small.not_ge) ⟨o,?_,r⟩)
          exact (ColAddr.resolve_of_resolve_lt host small).trans h
        · have eq := Option.some.inj (h.symm.trans host)
          subst o
          exact .inr (R5TRNest.first z chain (by rw [answer_eq,r]; rfl))
        have inner := EntryAddr.contains_of_resolve inc h large
        obtain ⟨B,hB⟩ := Option.isSome_iff_exists.mp (Closure.onStack_colAt (by rw [col]; rfl)
          ((ColAddr.resolve_spec ..).mp h).1)
        obtain ⟨F,step⟩ := resp_eq_some.mp r
        rw [hB,Option.getD_some] at step
        exact ih inner hB step (lt_of_lt_of_le (by rw [ColAddr.resolve_num h]; exact ColAddr.resolve_lt h)
          (Nat.le_of_lt_succ bound))
end R5TRNeighbors.Native
