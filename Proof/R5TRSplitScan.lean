import R5TRFibres
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
namespace R5TRSplit
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback
open Primrec (fst snd const)
noncomputable section

/-- The threshold is the one-based physical number of the mother. -/
def lead (c : Column) := (c.entries.head?.getD (0,.nil)).1
def source (H : Expr) (i : ℕ) := H.columns[i]?.getD .nil
def starts (r : ℕ) (H : Expr) := (List.range H.columns.length).filter fun i => lead (source H i) = r
def place (r : ℕ) (H : Expr) (i : ℕ) := (starts r H)[i]?.getD H.columns.length

theorem pr_lead : Primrec lead := fst.comp (Primrec.option_getD.comp
  (Primrec.list_head?.comp pr_entries) (const (0,Expr.nil)))

theorem pr_starts : Primrec (fun z : ℕ × Expr => starts z.1 z.2) := by
  have k := Primrec.list_range.comp (R5TRTrack.pr_width.comp (snd (α:=ℕ)))
  have h := pr_lead.comp (pr_source.comp ((snd.comp (fst (α:=ℕ × Expr) (β:=ℕ))).pair snd))
  refine (Primrec.list_flatMap (g:=fun (z : ℕ × Expr) i => if lead (source z.2 i) = z.1 then [i] else []) k
    (.mk (Primrec.ite (Primrec.eq.comp h (fst.comp fst)) (Primrec.list_cons.comp snd (const []))
      (const [])))).of_eq ?_
  rintro ⟨r,H⟩
  unfold starts
  generalize List.range H.columns.length = l
  induction l with
  | nil => rfl
  | cons a l ih => by_cases e : lead (source H a) = r <;> simp [e,ih]

theorem pr_total : Primrec (fun z : ℕ × Expr => (starts z.1 z.2).length) :=
  Primrec.list_length.comp pr_starts

theorem pr_place : Primrec (fun z : (ℕ × Expr) × ℕ => place z.1.1 z.1.2 z.2) :=
  Primrec.option_getD.comp (Primrec.list_getElem?.comp (pr_starts.comp fst) snd)
    (R5TRTrack.pr_width.comp (snd.comp fst))

variable {H : Expr} {i j r : ℕ}

theorem hit : j ∈ starts r H ↔ j < H.columns.length ∧ lead (source H j) = r := by
  simp [starts]

theorem get (h : i < (starts r H).length) : place r H i = (starts r H)[i] := by
  rw [place,List.getElem?_eq_getElem h]; rfl

theorem out (h : (starts r H).length ≤ i) : place r H i = H.columns.length := by
  rw [place,List.getElem?_eq_none h]; rfl

theorem marked (h : i < (starts r H).length) :
    place r H i < H.columns.length ∧ lead (source H (place r H i)) = r := by
  rw [get h]; exact hit.mp (List.getElem_mem h)

theorem increasing (hi : i < (starts r H).length) (l : i < j) : place r H i < place r H j := by
  by_cases hj : j < (starts r H).length
  · rw [get hi,get hj]
    exact List.pairwise_iff_getElem.mp (List.pairwise_lt_range.filter _) _ _ hi hj l
  rw [out (not_lt.mp hj)]; exact (marked hi).1

theorem inner (a : place r H i < j) (b : j < place r H (i+1)) : lead (source H j) ≠ r := by
  have lim : j < H.columns.length := by
    by_cases h : i+1 < (starts r H).length
    · exact b.trans (marked h).1
    rwa [out (not_lt.mp h)] at b
  intro e
  obtain ⟨k,h,f⟩ := List.mem_iff_getElem.mp (hit.mpr ⟨lim,e⟩)
  rw [←get h] at f
  rcases lt_trichotomy k i with l|l|l
  · exact (increasing h l).not_ge (f ▸ a.le)
  · subst k; exact a.ne f
  have t : place r H (i+1) ≤ place r H k := by
    rcases (show i+1 ≤ k from l).eq_or_lt with g|g
    · rw [g]
    exact (increasing (g.trans h) g).le
  exact b.not_ge (t.trans_eq f)

theorem locate (h : j < H.columns.length) (e : lead (source H 0) = r) :
    ∃ i, i < (starts r H).length ∧ ¬ j < place r H i ∧ j < place r H (i+1) := by
  obtain ⟨k,hk,eq⟩ := List.mem_iff_getElem.mp (hit.mpr (show 0 < H.columns.length ∧ _ from
    ⟨lt_of_le_of_lt (Nat.zero_le _) h,e⟩))
  rw [←get hk] at eq
  let P (t : ℕ) := j < place r H t
  have ex : ∃ t, P t := ⟨(starts r H).length,by unfold P; rw [out le_rfl]; exact h⟩
  have small := Nat.find_min' ex (show P (starts r H).length by unfold P; rw [out le_rfl]; exact h)
  have found := Nat.find_spec ex
  have first' : ∀ t, t < Nat.find ex → ¬P t := fun _ h => Nat.find_min ex h
  generalize Nat.find ex = t at small found first'
  cases t with
  | zero =>
    have z : place r H 0 ≤ place r H k := by
      cases k with
      | zero => exact le_rfl
      | succ k => exact (increasing (by omega) (Nat.zero_lt_succ k)).le
    exact (not_lt.mpr ((z.trans_eq eq).trans (Nat.zero_le j)) found).elim
  | succ i => exact ⟨i,small,first' _ (Nat.lt_succ_self i),found⟩

end
end R5TRSplit
