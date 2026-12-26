import R5TRNeighborsSupport
import R5TRLastWord
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5TRCapSupport
open BTBMS BTBMS.Scan R5TRTrack R5TRNest R5TRNeighbors.Native
open R4Validity (enc)
variable {E : Forest} {a c : ColAddr} {D : ℕ → Addr} {L : ℕ}

def Floor (E : Forest) (a c : ColAddr) : Prop :=
  ∀ {l : Column} {p : ℕ} {H : Forest}, E.colAt c = some l → l[0]? = some (p,H) → a.num 0 ≤ p

/-- The bound holds on the entire open interval of the same stack. -/
def AboveRoot (E : Forest) (a c : ColAddr) : Prop :=
  c.resolve 0 (a.num 0) = some a ∧ Floor E a c ∧
    ∀ {x o}, c.resolve 0 x = some o → a.num 0 < x → Floor E a o

theorem belowStack (ok : AboveRoot E a c) {x o} (h : c.resolve 0 x = some o)
    (lt : a.num 0 < x) : AboveRoot E a o := by
  refine ⟨(ColAddr.resolve_of_resolve_lt h lt).trans ok.1,ok.2.2 h lt,?_⟩
  intro y d g small
  exact ok.2.2 ((ColAddr.resolve_of_resolve_lt h (by
    rw [←ColAddr.resolve_num h]; exact ColAddr.resolve_lt g)).symm.trans g) small

theorem inHeight (v : InL E) {e : EntryAddr} (ok : AboveRoot E a e.col)
    (inc : e.Contains c) : AboveRoot E a c := by
  have host := EntryAddr.resolve_host inc
  have lt := ColAddr.resolve_lt ok.1
  refine ⟨(ColAddr.resolve_of_resolve_lt host lt).symm.trans ok.1,
    fun u g => lt.le.trans (floorAt v inc u g),?_⟩
  intro x o h low
  rcases lt_trichotomy x (e.col.num 0) with l|rfl|l
  · exact ok.2.2 ((ColAddr.resolve_of_resolve_lt host l).trans h) low
  · rw [Option.some.inj (h.symm.trans host)]; exact ok.2.1
  exact fun u g => lt.le.trans (floorAt v (EntryAddr.contains_of_resolve inc h l) u g)

variable {l : Column} {p k : ℕ} {H : Forest}
theorem trace (v : InL E) (z : answer (enc E) (D 0) = none) (chain : ∀ i, i < L → Good E D i)
    (ok : AboveRoot E (address (D L)) c) (col : E.colAt c = some l) (g : l[k]? = some (p,H)) :
    Traced D L p := by
  suffices ∀ t, c.num 0 < t → Traced D L p from this _ (Nat.lt_succ_self _)
  intro t
  induction t generalizing c l k p H with
  | zero => intro h; omega
  | succ t ih =>
    intro bound
    induction k generalizing p H with
    | zero => exact .inl (ok.2.1 col g)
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
        have host := ok.1
        rcases lt_trichotomy x (number (D L)) with small|rfl|large
        · refine .inr (oneEdge z chain (old.resolve_left small.not_ge) ⟨o,?_,r⟩)
          exact (ColAddr.resolve_of_resolve_lt host small).trans h
        · have eq := Option.some.inj (h.symm.trans host)
          subst o
          exact .inr (R5TRNest.first z chain (by rw [answer_eq,r]; rfl))
        have inner := belowStack ok h large
        obtain ⟨B,hB⟩ := Option.isSome_iff_exists.mp (Closure.onStack_colAt (by rw [col]; rfl)
          ((ColAddr.resolve_spec ..).mp h).1)
        obtain ⟨F,step⟩ := resp_eq_some.mp r
        rw [hB,Option.getD_some] at step
        exact ih inner hB step (lt_of_lt_of_le (by rw [ColAddr.resolve_num h]; exact ColAddr.resolve_lt h)
          (Nat.le_of_lt_succ bound))

/-- A first-parent path can only cross the root number by reading its first entry. -/
theorem crossing (v : InL E) {q : ℕ}
    (root : (parents E a)[0]? = some q) (seen : c.resolve 0 (a.num 0) = some a)
    (prev : ∀ {x o}, c.resolve 0 x = some o → a.num 0 < x → Floor E a o)
    (col : E.colAt c = some l) (get : l[0]? = some (p,H)) (high : q < p) : a.num 0 ≤ p := by
  have path := v.2.2.2.1 c ((Tree.mem_colAddrs_iff _ _).mpr (by rw [col]; rfl)) 0 p
    (by simp [parents,col,get])
  rw [cutQuery_zero,if_pos rfl] at path
  suffices a.num 0 ≤ p ∨ p ≤ q from this.resolve_right high.not_ge
  clear get high
  induction path with
  | refl => exact .inl (Nat.le_sub_one_of_lt (ColAddr.resolve_lt seen))
  | @tail x y _ edge ih =>
    have less := edge_lt v.1 edge
    obtain ⟨o,h,r⟩ := edge
    rw [resp_eq_parents,cursor_nil_right] at r
    rcases ih with u|u
    · rcases u.eq_or_lt with rfl|b
      · rw [Option.some.inj (h.symm.trans seen),root] at r
        exact .inr (Option.some.inj r).ge
      obtain ⟨B,hB⟩ := Option.isSome_iff_exists.mp (Closure.onStack_colAt (by rw [col]; rfl)
        ((ColAddr.resolve_spec ..).mp h).1)
      rw [parents,hB,Option.getD_some,List.getElem?_map,Option.map_eq_some_iff] at r
      obtain ⟨⟨_,_⟩,w,rfl⟩ := r
      exact .inl (prev h b hB w)
    exact .inr (less.le.trans u)
end R5TRCapSupport
