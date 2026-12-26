import R5TRNeighborsSplit
import R5TRLastWord
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace R5TRRestore.Native
open BTBMS BTBMS.Scan R5TRTrack R5TRNest R5TRNeighbors.Native
open R4Validity (enc)
variable {E : Forest} {e : EntryAddr} {b c : ColAddr} {t r : ℕ}

def Floor (E : Forest) (b c : ColAddr) :=
  ∀ p, (parents E c)[0]? = some p → b.num 0 ≤ p

def Barrier (E : Forest) (b c : ColAddr) :=
  c.resolve 0 (b.num 0) = some b ∧ Floor E b c ∧
  ∀ x o, b.num 0 < x → c.resolve 0 x = some o → Floor E b o

theorem restrict (h : Barrier E b c) {x : ℕ} {o : ColAddr}
    (l : b.num 0 < x) (a : c.resolve 0 x = some o) : Barrier E b o := by
  refine ⟨(ColAddr.resolve_of_resolve_lt a l).trans h.1,h.2.2 _ _ l a,?_⟩
  intro y d gt u
  have w := ColAddr.resolve_lt u
  rw [ColAddr.resolve_num a] at w
  exact h.2.2 _ _ gt ((ColAddr.resolve_of_resolve_lt a w).symm.trans u)

theorem inside (v : InL E) (h : e.col = b ∨ Barrier E b e.col)
    (u : e.Contains c) : Barrier E b c := by
  have ge : b.num 0 ≤ e.col.num 0 := h.elim (by rintro rfl; exact le_rfl) (fun w => (ColAddr.resolve_lt w.1).le)
  have lower {o} (w : e.Contains o) : Floor E b o := by
    intro p g
    rw [parents_getElem?,Option.map_eq_some_iff] at g
    obtain ⟨⟨q,F⟩,a,rfl⟩ := g
    obtain ⟨_,col,entry⟩ := Tree.colAt_of_entryAt a
    exact ge.trans (floorAt v w col entry)
  have host := EntryAddr.resolve_host u
  refine ⟨?_,lower u,?_⟩
  · rcases h with rfl|h
    · exact host
    exact (ColAddr.resolve_of_resolve_lt host (ColAddr.resolve_lt h.1)).symm.trans h.1
  intro x o lt a
  rcases lt_trichotomy x (e.col.num 0) with low|eq|high
  · exact (h.resolve_left (by rintro rfl; omega)).2.2 _ _ lt
      ((ColAddr.resolve_of_resolve_lt host low).trans a)
  · subst x
    cases a.symm.trans host
    exact (h.resolve_left (by rintro rfl; omega)).2.1
  exact lower (EntryAddr.contains_of_resolve u a high)

theorem bodyBarrier {l : ℕ} (v : InL E) (first : (parents E (atCol e l))[0]? = some (e.col.num 0))
    (inner : ∀ i, l < i → i < r → ∃ p, (parents E (atCol e i))[0]? = some p ∧ e.col.num 0 < p)
    (lt : l < t) (tr : t < r) : Barrier E (atCol e l) (atCol e t) := by
  have bound (i) (low : l < i) (high : i < r) : Floor E (atCol e l) (atCol e i) := by
    intro p g
    have path := pathRoot v (show l < i+1 by omega) first
      (fun j a b => inner j a (by omega)) low.le (Nat.lt_succ_self i)
    rcases Relation.ReflTransGen.cases_head path with eq|⟨q,⟨o,a,z⟩,tail⟩
    · simp only [atCol,Closure.num_heightPath] at eq; omega
    rw [resolves e (Nat.lt_succ_self i)] at a
    cases a
    rw [Scan.resp_eq_parents,cursor_nil_right,g] at z
    cases z
    exact path_le v.1 tail
  refine ⟨resolves e lt,bound t lt tr,?_⟩
  intro x o gt a
  have low := ColAddr.resolve_lt a
  simp only [atCol,Closure.num_heightPath] at gt low
  let j := x - (e.col.num 0 + 1)
  have high : j < t := by unfold j; omega
  have eq : (atCol e j).num 0 = x := by rw [atCol,Closure.num_heightPath]; unfold j; omega
  have w := resolves e high
  rw [eq] at w
  cases a.symm.trans w
  exact bound j (by unfold j; omega) (high.trans tr)

variable {D : ℕ → Addr} {L : ℕ} {l : Column} {k p : ℕ} {H : Forest}
theorem support (v : InL E) (z : answer (enc E) (D 0) = none) (chain : ∀ i, i < L → Good E D i)
    (inc : Barrier E (address (D L)) c) (col : E.colAt c = some l) (g : l[k]? = some (p,H)) :
    Traced D L p := by
  suffices ∀ t, c.num 0 < t → Traced D L p from this _ (Nat.lt_succ_self _)
  intro t
  induction t generalizing c l k p H with
  | zero => intro h; omega
  | succ t ih =>
    intro bound
    induction k generalizing p H with
    | zero => exact .inl (inc.2.1 p (by simp [parents,col,g]))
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
        have host := inc.1
        rcases lt_trichotomy x (number (D L)) with small|rfl|large
        · refine .inr (oneEdge z chain (old.resolve_left small.not_ge) ⟨o,?_,r⟩)
          exact (ColAddr.resolve_of_resolve_lt host small).trans h
        · have eq := Option.some.inj (h.symm.trans host)
          subst o
          exact .inr (R5TRNest.first z chain (by rw [answer_eq,r]; rfl))
        have inner := restrict inc large h
        obtain ⟨B,hB⟩ := Option.isSome_iff_exists.mp (Closure.onStack_colAt (by rw [col]; rfl)
          ((ColAddr.resolve_spec ..).mp h).1)
        obtain ⟨F,step⟩ := resp_eq_some.mp r
        rw [hB,Option.getD_some] at step
        exact ih inner hB step (lt_of_lt_of_le (by rw [ColAddr.resolve_num h]; exact ColAddr.resolve_lt h)
          (Nat.le_of_lt_succ bound))
end R5TRRestore.Native
