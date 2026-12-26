import R5TRClosedSelectChart
import R5TRClosedStrict
import R5TROldColumnPay
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRClosedSelect
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRFibres R5TRNeighbors R5TRAssembly
open R5TRJoined (root rootAt rate closed chosen below_iff Bounds)
open R5TRClosed (record)
open R5TRPropagate (event Register)
open R5TRBooks (domainAt)
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}
  {a : Start f facts} {q x y u p b : M.R} {s L D t : M.N} {A : M.R}
local notation "free₀" => free G (G.numeral G.zero)
local notation "row₀" => R5TRJoined.row a free₀
variable {v r tok : M.R} {S : M.F} {n : ℕ}

theorem closedBound (seed : ∀ i, Seeded a (Rows.mother G (G.col q i)))
    (loc : Located f q u x) (pair : ClosedPair f x y) :
    (closed f).has x ∧ Below G (rate f a.W) (closed f) x y :=
  ⟨R5TRJoined.member pair,(below_iff a pair).mpr ⟨selected seed loc pair,
    R5TRClosedStrict.pairStrict facts pair⟩⟩

/-- The entire original `Bounds` on the intersection with the selected mother set. -/
theorem bounds (d : R5TRJoined.Actual a) (inc : ∀ p, M.upper p S → M.upper p a.U)
    (req : a.Offers n (restrict a S) q) : Bounds a (rate f a.W) (closed f) q := by
  obtain ⟨off,seed⟩ := ofOffers req
  have fam := a.family inc off
  obtain ⟨_,token,_⟩ := Request.grant G a.W a.F (t:=q) (fun i => a.written _ (fam i))
  exact ⟨fun _ _ _ => closedBound seed,R5TROldColumn.oldFamily d.tail d.price fam token⟩

theorem complete (d : R5TRJoined.Actual a) (fam : a.FamilyAt q)
    (orig : Chosen G a.P (row₀) v) (stay : ∀ i, (initial a).has (G.col v i)) :
    Bounds a (rate f a.W) (closed f) q := by
  obtain ⟨_,token,_⟩ := Request.grant G a.W a.F (t:=q) (fun i => a.written _ (fam i))
  refine ⟨?_,R5TROldColumn.oldFamily d.tail d.price fam token⟩
  intro u x y loc pair
  obtain ⟨j,_,_,_,_,_,_,_,hit⟩ := original fam orig loc pair
  exact (R5TRClosedStrict.bound_iff a pair).mpr (hit.mp (stay j))

/-- The two choices agree exactly when the full winner stays in the restricted pool. -/
theorem agree (orig : Chosen G a.P (row₀) v) (seed : Chosen G a.P (initial a) r) :
    v = r ↔ ∀ i, (initial a).has (G.col v i) := by
  refine ⟨fun e => e.symm ▸ seed.1.1,?_⟩
  intro stay
  rw [←rowEq] at orig
  have h : Chosen G a.P (initial a) v :=
    ⟨⟨stay,orig.1.2⟩,fun u l => orig.2 u ⟨fun i => (l.1 i).1,l.2⟩⟩
  exact (chooseBad G _ _ a.price.paid (initialLow a)
    (fun _ z => a.price.support _ (R5TRClosed.inDomain a z.1)) ⟨_,seed.1⟩).unique h seed

/-- A failure has two witnesses in the same original free row, an outsider
and a genuine first price difference against the independently chosen subrow. -/
theorem obstruction (d : R5TRJoined.Actual a) (fam : a.FamilyAt q)
    (orig : Chosen G a.P (row₀) v) (seed : Chosen G a.P (initial a) r)
    (fail : ¬ Bounds a (rate f a.W) (closed f) q) :
    (∃ j, ¬(initial a).has (G.col v j)) ∧ ∃ k, Words.wins G a.P v r k := by
  have out := mt (complete d fam orig) fail
  have ne := mt (agree orig seed).mp out
  refine ⟨not_forall.mp out,?_⟩
  rw [←rowEq] at orig
  obtain ⟨i,pre,dif⟩ := Words.first G ne
  have supp := fun z (h : (R5TRClosed.firstPool a).has z) => a.price.support _ (R5TRClosed.inDomain a h)
  rcases a.price.paid.order.tri _ _ (supp _ (orig.1.1 i)) (supp _ (seed.1.1 i).1) with l|e|l
  · exact ⟨i,pre,l⟩
  · exact (dif e).elim
  exact (orig.2 r ⟨fun j => (seed.1.1 j).1,seed.1.2⟩ i ⟨fun j h => (pre j h).symm,l⟩).elim

/-- No hypothesis on the new selection. The original old-name bound still
uses the original family, so the joint conclusion uses both memberships. -/
theorem onBoth (d : R5TRJoined.Actual a) (fam : a.FamilyAt q) {H : M.F} (h : Reselect a H)
    (sel : ∀ i, M.upper (Rows.mother G (G.col q i)) (R5TRBooks.mothers a.W H)) :
    Bounds a (rate f a.W) (closed f) q := by
  obtain ⟨_,token,_⟩ := Request.grant G a.W a.F (t:=q) (fun i => a.written _ (fam i))
  exact ⟨fun _ _ _ => closedBound (fun i => seedMothers h (sel i)),
    R5TROldColumn.oldFamily d.tail d.price fam token⟩

variable (f) (facts : Facts M) (w : HasW G) (sch : RealClock.Scheme G)
local notation "T" => Start.actual f facts w sch

theorem actualBounds (inc : ∀ p, M.upper p S → M.upper p (T).U)
    (req : (T).Offers n (restrict T S) q) : Bounds T (rate f (T).W) (closed f) q :=
  bounds (R5TRJoined.actual f facts w sch) inc req

theorem alternative : ∃ H v, Reselect T H ∧ Chosen G (T).P (initial T) v ∧
    (∀ i, R5TRBooks.Picked (G:=G) H (event G G.zero false) free₀ (G.col v i)) ∧
    ∀ q, (∀ i, M.upper (Rows.mother G (G.col q i)) (R5TRBooks.mothers (T).W H)) →
      ∀ u x y, Located f q u x → ClosedPair f x y →
        (closed f).has x ∧ Below G (rate f (T).W) (closed f) x y := by
  obtain ⟨H,h⟩ := existsReselect T sch
  obtain ⟨v,pick,_⟩ := choice f facts w sch
  exact ⟨H,v,h,pick,marked h pick,fun _ fam _ _ _ => closedBound (fun i => seedMothers h (fam i))⟩
end
end R5TRClosedSelect
