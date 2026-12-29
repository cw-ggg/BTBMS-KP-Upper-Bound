import R5KWideSeedTest

/-! 永久落点要求仍为原始活动森林，允许在实际整批反射后再到达。 -/
set_option autoImplicit false
noncomputable section
namespace R5KWideSeed
open BTBMS QB.History.Phys R5KFullRoute R5KLowerRestart Route
open R5KLowerGap (tip fourth starStd star_lt)
open R5TRExtraComplete (globalWO)
open OneY.PairPTO.KB

abbrev fifth : BTBMS.Std := ⟨seed 5,.seed 5⟩

theorem stem : Path fifth.val fourth.val [0] :=
  .move (by decide +kernel) (R5AdmissibleDomain.seed_strict (by decide : 4 < 5))
    (by simp) (.stop _)

def extra : BTBMS.Std := ⟨child (seed 5) 1,.expand 1 (.seed 5) (child_spec (.seed 5) 1)⟩

theorem fork : Path fifth.val extra.val [1] ∧ fourth.val < extra.val := by
  have t : fourth.val < extra.val := by decide +kernel
  refine ⟨.move (child_spec (.seed 5) 1) (by decide +kernel) ?_ (.stop _),t⟩
  intro i h V e
  have k : i = 0 := by omega
  subst i
  have b : expand fifth.val 0 = some fourth.val := by decide +kernel
  exact (Option.some.inj (e.symm.trans b)).trans_lt t

theorem left {E p} (a : Path fourth.val E p) : Path fifth.val E (0::p) :=
  .move (by decide +kernel) (R5AdmissibleDomain.seed_strict (by decide : 4 < 5)) (by simp) a

abbrev old (P : Route) := Set.Iio P.last

structure Anchors (P : Route) where
  atName : old P → BTBMS.Std
  active : ∀ x, ∃ s, P.physical.active s x.val (atName x).val
  low : ∀ x, (atName x).val < tip.val
  least : ∀ x s (E : BTBMS.Std), P.physical.active s x.val E.val → (atName x).val ≤ E.val

variable {P : Route}

def anchors (P : Route) : Anchors P := by
  let pool (x : old P) : Set BTBMS.Std := {E | ∃ s, P.physical.active s x.val E.val}
  have available (x : old P) : ∃ z ∈ pool x, z.val < tip.val := by
    obtain ⟨F,s,l,a⟩ := P.physical.descend P.physical.root starStd x.property
    exact ⟨⟨F,s⟩,a,l⟩
  choose f a m using fun x => globalWO.wf.has_min (pool x)
    (show (pool x).Nonempty from ⟨_,(available x).choose_spec.1⟩)
  refine ⟨f,a,?_,fun x s E h => not_lt.mp (m x E ⟨s,h⟩)⟩
  intro x
  obtain ⟨E,v,k⟩ := available x
  exact (not_lt.mp (show ¬E.val < (f x).val from m x E v)).trans_lt k

namespace Anchors
variable (w : Anchors P) {x y : old P}

theorem mono (l : y < x) : (w.atName y).val < (w.atName x).val := by
  obtain ⟨_,a⟩ := w.active x
  obtain ⟨F,t,u,s,v⟩ := P.physical.descend a (w.atName x).property l
  exact (w.least _ s ⟨F,t⟩ v).trans_lt u

def row (x : old P) : Below fourth := ⟨w.atName x,(w.low x).trans star_lt⟩
def slot (x : old P) := 0 :: address (w.row x)

theorem slot_read (x : old P) : Path fifth.val (w.atName x).val (w.slot x) :=
  left (address_spec (w.row x))

theorem slot_iff : Before (w.slot x) (w.slot y) ↔ x < y := by
  rw [(w.slot_read x).compare (w.slot_read y)]
  refine ⟨fun t => lt_of_not_ge ?_,w.mono⟩
  intro h
  rcases h.eq_or_lt with e|l
  · exact t.ne (congrArg (fun x => (w.atName x).val) e.symm)
  exact t.asymm (w.mono l)

/-- 真反射可停在中间森林检查指针，再沿最小下标路径回到较小名的永久落点。 -/
theorem reflect (fair : P.Fair) (l : y < x) {c u : P.Name} {β : Cost P.Name}
    (ctrl : P.Edge c u β) (L : List P.Name) (lt : ∀ a ∈ L, a < u)
    (A : List P.Triple) (inside : ∀ e ∈ A, P.Edge e.1 e.2.1 e.2.2 ∧ e.2.1 < u)
    (D : List P.Pair) (ends : ∀ e ∈ D, P.Edge e.1 u e.2 ∧ P.Cheaper e.2 β) :
    ∃ f, P.Reflected c u L A D f ∧ ∃ t₀, ∀ t ≥ t₀, ∃ F p q,
      p ≠ [] ∧ follow fifth.val (w.slot x ++ p) = some F ∧ IsStd F ∧
      F < (w.atName x).val ∧ P.physical.active t y.val F ∧
      P.Display t F ((c,u,β) :: (A ++ (D.map fun e => (e.1,u,e.2)) ++ P.reflected c f A D)) ∧
      Path F (w.atName y).val q ∧
      follow fifth.val (w.slot x ++ p ++ q) = some (w.atName y).val := by
  obtain ⟨s,v⟩ := w.active x
  obtain ⟨f,r,t₀,g⟩ := native_batch fair v (w.atName x).property (show y.val < x.val from l)
    ctrl L lt A inside D ends
  refine ⟨f,r,t₀,fun t b => ?_⟩
  obtain ⟨F,h,z,a,d⟩ := g t b
  have ne : (w.atName x).val ≠ Tree.empty := fun e =>
    ((w.mono l).trans_eq e).not_ge (Closure.empty_le_forest _)
  have lower := R5KUpper.reach_lt (w.atName x).property ne h
  obtain ⟨p,n,e⟩ := h
  obtain ⟨q,k⟩ := locate ⟨F,z⟩ (w.atName y) (w.least y t ⟨F,z⟩ a)
  have followF : follow fifth.val (w.slot x ++ p) = some F := by
    rw [follow_append,(w.slot_read x).read.1]; exact e
  exact ⟨F,p,q,n,followF,z,lower,a,d,k,by rw [follow_append,followF]; exact k.read.1⟩
end Anchors

#print axioms fork
#print axioms Anchors.reflect
#print axioms Anchors.slot_iff
end R5KWideSeed
