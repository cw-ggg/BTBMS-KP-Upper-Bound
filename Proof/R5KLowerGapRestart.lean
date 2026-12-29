import R5KLowerGapPrice

/-! The restart minimum uses only accessibility of the given standard cap. -/
set_option autoImplicit false
namespace R5KLowerGap
open BTBMS BTBMS.Hier BTBMS.Descent R4Validity Ordinal QB.History.Phys
universe u

def tip : BTBMS.Std := ⟨star,starStd⟩
def fourth : BTBMS.Std := ⟨seed 4,.seed 4⟩
abbrev Segment := {x : BTBMS.Std // BTBMS.Std.lt x tip}
abbrev earlier := Subrel BTBMS.Std.lt (fun x => BTBMS.Std.lt x tip)

theorem acc (h : ∃ κ : Cardinal.{u}, IsWeaklyMahlo 3 κ) : Acc BTBMS.Std.lt tip := by
  obtain ⟨_,a⟩ := seed_config jInterface 4 h
  exact acc_below jInterface (.seed 4) a tip star_lt.le

theorem localOrder (a : Acc BTBMS.Std.lt tip) : IsWellOrder Segment earlier where
  wf := ⟨fun x => InvImage.accessible (fun z : Segment => z.val) (a.inv x.property)⟩
  trichotomous _ _ h k := Subtype.ext (Subtype.ext (le_antisymm (not_lt.mp k) (not_lt.mp h)))

noncomputable def rho (a : Acc BTBMS.Std.lt tip) := @Ordinal.type Segment earlier (localOrder a)

variable {X : Type} [LinearOrder X]

structure Restart (b : X) where
  born : X → ℕ
  active : ℕ → X → Forest → Prop
  root : active 0 b star
  change : ∀ {s x E}, active s x E → IsStd E → ∀ y, y < x → ∀ t,
    s ≤ t → born x ≤ t → born y ≤ t → E ≠ Tree.empty ∧ ∃ F, NonemptyReach E F ∧ active t y F

variable {b : X}


theorem Restart.descend (r : Restart b) {s x E y} (h : r.active s x E) (st : IsStd E) (l : y < x) :
    ∃ F, IsStd F ∧ F < E ∧ ∃ t, r.active t y F := by
  obtain ⟨ne,F,p,k⟩ := r.change h st y l (max s (max (r.born x) (r.born y)))
    (le_max_left ..) ((le_max_left ..).trans (le_max_right ..))
    ((le_max_right ..).trans (le_max_right ..))
  exact ⟨F,p.reach.std st,R5KUpper.reach_lt st ne p,_,k⟩
/-- Delete the last name. Every remaining cell is strictly below the cap. -/
theorem Restart.embed (r : Restart b) (a : Acc BTBMS.Std.lt tip) :
    Nonempty (((· < ·) : Set.Iio b → Set.Iio b → Prop) ↪r earlier) := by
  let cells (x : Set.Iio b) : Set Segment := {z | ∃ s, r.active s x.val z.val.val}
  have non (x : Set.Iio b) : (cells x).Nonempty := by
    obtain ⟨F,st,l,p⟩ := r.descend r.root starStd x.property
    exact ⟨⟨⟨F,st⟩,l⟩,p⟩
  choose e mem least using fun x => (localOrder a).wf.has_min (cells x) (non x)
  have inc {x y : Set.Iio b} (lt : x < y) : earlier (e x) (e y) := by
    obtain ⟨s,h⟩ := mem y
    obtain ⟨F,st,l,p⟩ := r.descend (y := x.val) h (e y).val.property lt
    let z : Segment := ⟨⟨F,st⟩,l.trans (e y).property⟩
    exact lt_of_le_of_lt (not_lt.mp (least x z p)) l
  letI := localOrder a
  exact ⟨RelEmbedding.ofMonotone e fun _ _ h => inc h⟩

theorem Restart.bound (r : Restart b) (a : Acc BTBMS.Std.lt tip) :
    ∃ o : IsWellOrder (Set.Iio b) (· < ·), @Ordinal.type _ (· < ·) o ≤ rho a := by
  letI := localOrder a
  obtain ⟨e⟩ := r.embed a
  letI := e.isWellOrder
  exact ⟨inferInstance,e.ordinal_type_le⟩

theorem rank_eq (o : IsWellOrder BTBMS.Std BTBMS.Std.lt) :
    rho (o.wf.apply tip) = @Ordinal.typein _ BTBMS.Std.lt o tip := by
  letI := o
  exact Ordinal.type_subrel _ _

#print axioms acc
#print axioms Restart.embed
end R5KLowerGap
