import OrdinalBridge.Refresh.RepeatPoint
import OrdinalBridge.Refresh.Breaks

/-! A second compression on top of the original physical first failures.
States may remember arbitrary histories. The controller may choose among
several continuations after observing a failure. -/
set_option autoImplicit false
namespace WeakRelay.LinkFair.Refresh.Second
open OmegaY YNext.TreeBook Incoming Ordinal Relation
open OrdinalBridge.FairSeed (two two_bounds)
open OrdinalBridge.TbmsLower.Higher.Multi.Relift (Fan fan_bound)
open IBLP (Diagram)
open IBLP.Shift (R)
open scoped Ordinal
noncomputable section
variable {K r : ℕ} {p : Play K r} {c : Quota p} {q : Frame → ℕ} {S : Type}
  {β : Ordinal.{0}} {a b t : S}

/-- `paid` is allowed to be a proper subset of the moves that become cheaper.
`lift` asks for just one reply per first failure, with unrestricted new memory. -/
structure Controller (c : Quota p) (q : Frame → ℕ) (S : Type) where
  atPoint : S → Point p
  move : S → S → Prop
  sound : ∀ {a b}, move b a → c.Break q (atPoint b) (atPoint a)
  lift : ∀ {a u}, c.Break q u (atPoint a) → ∃ b, move b a ∧ atPoint b = u
  price : S → Ordinal.{0}
  paid : S → S → Prop
  valid : ∀ {a b}, paid b a → move b a ∧ price b < price a

namespace Controller
variable (s : Controller c q S)

def fail (b a : S) := ∃ t, ReflTransGen s.paid t a ∧ s.move b t ∧ ¬ s.paid b t

def initial (a : S) := c.height q (s.atPoint a)

theorem step (e : s.move b a) : s.initial b < s.initial a := c.drop (s.sound e)

theorem travel (e : ReflTransGen s.paid t a) : s.initial t ≤ s.initial a := by
  induction e with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans (s.step (s.valid h).1).le

theorem falls (e : s.fail b a) : s.initial b < s.initial a := by
  obtain ⟨_,h,m,_⟩ := e
  exact (s.step m).trans_le (s.travel h)

theorem wf : WellFounded s.fail :=
  (InvImage.wf s.initial wellFounded_lt).mono fun _ _ => s.falls

def height (a : S) := (s.wf.apply a).rank

theorem drop (e : s.fail b a) : s.height b < s.height a := Acc.rank_lt_of_rel (s.wf.apply a) e

theorem short (a : S) : s.height a ≤ s.initial a := by
  induction a using s.wf.induction with
  | h a ih =>
    rw [height,Acc.rank_eq,Ordinal.iSup_le_iff]
    exact fun i => Order.succ_le_iff.mpr ((ih _ i.property).trans_lt (s.falls i.property))

theorem long (cap : ∀ a, s.price a ≤ β) (a : S) :
    s.initial a ≤ (β+1) * s.height a + s.price a := by
  induction a using s.wf.induction with
  | h a ih =>
    suffices ∀ t, ReflTransGen s.paid t a →
        s.initial t ≤ (β+1) * s.height a + s.price t from this a .refl
    have w : WellFounded s.move :=
      (InvImage.wf s.initial wellFounded_lt).mono fun _ _ => s.step
    intro t
    induction t using w.induction with
    | h t inner =>
      intro path
      rw [initial,Quota.height,Acc.rank_eq,Ordinal.iSup_le_iff]
      rintro ⟨u,e⟩
      apply Order.succ_le_iff.mpr
      obtain ⟨b,m,rfl⟩ := s.lift e
      change s.initial b < _
      by_cases pay : s.paid b t
      · exact (inner _ m (.head pay path)).trans_lt ((isNormal_add_right _).strictMono (s.valid pay).2)
      have f : s.fail b a := ⟨t,path,m,pay⟩
      have l : s.initial b < (β+1) * Order.succ (s.height b) := by
        rw [Ordinal.mul_succ]
        exact (ih b f).trans_lt ((isNormal_add_right _).strictMono ((cap b).trans_lt (Order.lt_succ _)))
      have h := (isNormal_mul_right (Order.bot_lt_succ β)).monotone (Order.succ_le_iff.mpr (s.drop f))
      exact (l.trans_le h).trans_le le_self_add

theorem exact_height (cap : ∀ a, s.price a ≤ β) (h : β < s.initial a)
    (fixed : ω ^ s.initial a = s.initial a) : s.height a = s.initial a := by
  have add := isPrincipal_add_omega0_opow (s.initial a)
  have mul := isPrincipal_mul_omega0_opow_opow (s.initial a)
  rw [fixed] at add
  rw [fixed,fixed] at mul
  apply le_antisymm (s.short a)
  by_contra! low
  exact (add (mul (add h (one_lt_omega0.trans_le (fixed_large fixed))) low)
    ((cap a).trans_lt h)).not_ge (s.long cap a)

/-- A single residual failure already has a subtree above every price in
this controller. The reply to that failure cannot repair the bound. -/
theorem overshoot (cap : ∀ a, s.price a ≤ β) (h : β < s.initial a)
    (fixed : ω ^ s.initial a = s.initial a) :
    ∃ b, s.fail b a ∧ β < s.height b := by
  have add := isPrincipal_add_omega0_opow (s.initial a)
  rw [fixed] at add
  have u : Order.succ β < s.height a := (add h (one_lt_omega0.trans_le (fixed_large fixed))).trans_eq
    (s.exact_height cap h fixed).symm
  rw [height,Acc.rank_eq,Ordinal.lt_iSup_iff] at u
  obtain ⟨b,l⟩ := u
  exact ⟨_,b.property,Order.succ_lt_succ_iff.mp l⟩

end Controller

theorem binary {c : Quota (game 1)} (s : Controller c q S) (h : s.atPoint a = origin 1)
    (base : β < two 1) (allowed : ∀ t, ∃ V, Fan β V ∧ s.price t ≤ R V) :
    s.height a = two 1 ∧ ∃ b, s.fail b a ∧ ∀ {V}, Fan β V → R V < s.height b := by
  obtain ⟨δ,d,g⟩ := fan_bound base
  have cap (t) : s.price t ≤ δ := by obtain ⟨V,f,p⟩ := allowed t;exact p.trans (g f)
  have e : s.initial a = two 1 := by rw [Controller.initial,h];exact Quota.higher q 0 c
  have u := d.trans_eq e.symm
  have f : ω ^ s.initial a = s.initial a := by rw [e];exact (two_bounds 1).2.2.1
  obtain ⟨b,l,t⟩ := s.overshoot cap u f
  exact ⟨(s.exact_height cap u f).trans e,b,l,fun v => (g v).trans_lt t⟩

theorem gamma_gap (r : ℕ) : two 1 < PTO.Fair.gamma 2 r := by
  induction r with
  | zero => exact (two_bounds 1).2.1
  | succ r ih => exact ih.trans ((typein_lt_type _ 0).trans (PTO.Fair.gamma_gap 2 r))

theorem at_zero {c : Quota (bandGame 1 r)} (s : Controller c q S)
    (h : s.atPoint a = Incoming.zero 1 r) (cap : ∀ t, s.price t ≤ two 1) :
    s.height a = PTO.Fair.gamma 2 r ∧ ∃ b, s.fail b a ∧ two 1 < s.height b := by
  have e : s.initial a = PTO.Fair.gamma 2 r := by
    rw [Controller.initial,h]
    exact (c.exact_height _ _ (by rw [zero_depth];exact B_gamma r)
      (by rw [zero_depth];exact PTO.Fair.gamma_fixed 1 r)).trans (zero_depth ..)
  have u := (gamma_gap r).trans_eq e.symm
  have f : ω ^ s.initial a = s.initial a := by rw [e];exact PTO.Fair.gamma_fixed 1 r
  exact ⟨(s.exact_height cap u f).trans e,s.overshoot cap u f⟩

theorem third (q : ℕ → Frame → ℕ) (c : ∀ r, Quota (bandGame 1 r)) {S : ℕ → Type}
    (s : ∀ r, Controller (c r) (q r) (S r)) (a : ∀ r, S r)
    (h : ∀ r, (s r).atPoint (a r) = Incoming.zero 1 r) (cap : ∀ r t, (s r).price t ≤ two 1) :
    PTO.b 3 = ⨆ r, (s r).height (a r) := by
  rw [seed_exits q 1]
  exact iSup_congr fun r => (zero_depth ..).trans (at_zero (s r) (h r) (cap r)).1.symm

#print axioms Controller.step
#print axioms Controller.travel
#print axioms Controller.falls
#print axioms Controller.wf
#print axioms Controller.drop
#print axioms Controller.short
#print axioms Controller.long
#print axioms Controller.exact_height
#print axioms Controller.overshoot
#print axioms binary
#print axioms gamma_gap
#print axioms at_zero
#print axioms third
end
end WeakRelay.LinkFair.Refresh.Second
