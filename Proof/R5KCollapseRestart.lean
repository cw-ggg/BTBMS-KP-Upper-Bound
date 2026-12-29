import R5KCollapseNames

/-! Arbitrary waiting, followed by a strict change of name. All marked
stages enter the operational minimum in `R5KUpper.Restart.embedding`. -/
set_option autoImplicit false
namespace R5KCollapse.Route
open BTBMS QB.History.Phys Price R5KUpper
variable {n s t : ℕ} {P : Route n} {E : Forest} {a b : P.Name}

theorem wait (hs : a.born ≤ s) (le : s ≤ t) (std : IsStd E) (k : ℕ)
    (h : Working (P.graph s) (P.pos a s) (k+(t-s)) E) :
    ∃ F, Reach E F ∧ Working (P.graph t) (P.pos a t) k F := by
  induction t, le using Nat.le_induction generalizing k with
  | base => exact ⟨_,⟨[],rfl⟩,by simpa using h⟩
  | succ t e ih =>
    rw [show k+(t+1-s) = (k+1)+(t-s) by omega] at h
    obtain ⟨F,p,r⟩ := ih (k+1) h
    obtain ⟨G,q,d⟩ := r.step (p.std std) (P.step t)
    rw [next (hs.trans e)]
    exact ⟨_,p.trans q.reach,d⟩

def active (P : Route n) (s : ℕ) (a : P.Name) (E : Forest) :=
  a.born ≤ s ∧ Ready (P.graph s) (P.pos a s) E

theorem change_name (h : P.active s a E) (std : IsStd E) (l : b < a) (le : s ≤ t)
    (hb : b.born ≤ t) : ∃ F, NonemptyReach E F ∧ P.active t b F := by
  obtain ⟨G,p,w⟩ := h.2.start std (t-s)
  rw [Nat.add_comm (t-s) 1] at w
  obtain ⟨H,q,d⟩ := wait h.1 le (p.reach.std std) 1 w
  have ha := h.1.trans le
  obtain ⟨F,u,f⟩ := d.switch (q.std (p.reach.std std)) (width ha) ((lt_at hb ha).mp l)
  exact ⟨_,(p.reach.trans q).then_pos u,hb,f⟩

def restart (P : Route n) : Restart P.Name (n+2) where
  born := Name.born
  active := P.active
  switch := fun h std _ l _ le _ hb => ⟨h.2.ne,change_name h std l le hb⟩
  start := by
    intro a
    obtain ⟨E,p,r⟩ := init P.start
    have f : P.active 0 P.last E := ⟨le_rfl,r⟩
    rcases (greatest a).lt_or_eq with l|rfl
    · obtain ⟨F,u,d⟩ := change_name f (p.reach.std (R4Forest.child_spec _).2.1) l
        (Nat.zero_le a.born) le_rfl
      exact ⟨_,_,p.reach.trans u.reach,d⟩
    exact ⟨_,_,p.reach,f⟩

theorem embedding (P : Route n) (w : IsWellOrder R4Forest.Below (· < ·)) :
    ∃ e : P.Name → R4Forest.Closed (n+2), StrictMono e := (P.restart).embedding w

theorem wf (P : Route n) (w : IsWellOrder R4Forest.Below (· < ·)) :
    WellFounded ((· < ·) : P.Name → P.Name → Prop) := by
  obtain ⟨f,h⟩ := closed_embedding (P.embedding w).choose_spec
  exact Subrelation.wf (fun l => h l) (InvImage.wf f w.wf)

#print axioms restart
#print axioms embedding
end R5KCollapse.Route
