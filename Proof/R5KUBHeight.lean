import R5KUniformSourceMachine

/-! 任意二元关系的下降高度。存在模拟允许同一点答复许多要求。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace R5KUB
open OneY.PairPTO Calibration Ordinal R5KFullRoute
open R5KClosure (Rel)
open scoped Classical

abbrev O := Ordinal.{0}

def Tall (r : Rel) : Prop := ∃ C : ℕ → O → Prop,
  (∀ b < κ, ∃ x, C x b) ∧ (∀ x b, C x b → ∀ a < b, ∃ y, r y x ∧ C y a)

def Small (r : Rel) : Prop := ∃ b < κ, ∃ f : ℕ → O, (∀ x, f x < b) ∧
  ∀ x y, r x y → f x < f y

variable {r s : Rel}

theorem Tall.excludes (t : Tall r) (l : Small r) : False := by
  obtain ⟨C,all,step⟩ := t
  obtain ⟨b,h,f,cap,drop⟩ := l
  have le (a : O) : ∀ x, C x a → a ≤ f x := by
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      intro x u
      refine le_of_forall_lt fun z k => ?_
      obtain ⟨y,e,d⟩ := step x a u z k
      exact (ih z k y d).trans_lt (drop y x e)
  obtain ⟨x,e⟩ := all b h
  exact (cap x).not_ge (le _ x e)

def support (r : Rel) : O → ℕ → Prop :=
  wellFounded_lt.fix fun b ih x => ∀ a, ∀ h : a < b, ∃ y, r y x ∧ ih a h y

theorem support_eq (b : O) (x : ℕ) : support r b x ↔
    ∀ a < b, ∃ y, r y x ∧ support r a y := by
  unfold support
  rw [WellFounded.fix_eq]

theorem small_of_not_tall (h : ¬Tall r) : Small r := by
  have miss : ∃ b < κ, ∀ x, ¬support r b x := by
    by_contra! e
    exact h ⟨fun x b => support r b x,e,fun _ _ u => (support_eq _ _).mp u⟩
  obtain ⟨b,l,p⟩ := miss
  let F (x : ℕ) := {z | ¬support r z x}
  have non (x) : (F x).Nonempty := ⟨b,p x⟩
  let f (x) := WellFounded.min wellFounded_lt (F x) (non x)
  have fails (x) : ¬support r (f x) x := wellFounded_lt.min_mem (F x) (non x)
  have least (x a) (q : ¬support r a x) : f x ≤ a := le_of_not_gt (wellFounded_lt.not_lt_min (F x) q)
  refine ⟨Order.succ b,?_,f,fun x => Order.lt_succ_iff.mpr (least x _ (p x)),?_⟩
  · exact (Order.succ_le_iff.mpr (epsilonAbove_lt b)).trans_lt (R5KClosure.jump l)
  intro x y edge
  obtain ⟨a,q⟩ := not_forall.mp ((support_eq _ _).not.mp (fails y))
  obtain ⟨k,m⟩ := Classical.not_imp.mp q
  exact (least x a fun v => m ⟨x,edge,v⟩).trans_lt k

theorem small_iff : Small r ↔ ¬Tall r := ⟨fun l t => t.excludes l,small_of_not_tall⟩

theorem tall_of_chain {g : ℕ → ℕ} (h : ∀ n, r (g (n+1)) (g n)) : Tall r := by
  refine ⟨fun x _ => ∃ n, x = g n,fun _ _ => ⟨_,0,rfl⟩,?_⟩
  rintro _ _ ⟨n,rfl⟩ _ _
  exact ⟨_,h n,n+1,rfl⟩

theorem small_order (w : IsWellOrder ℕ r) : Small r ↔ @type _ r w < κ := by
  letI := w
  constructor
  · intro h
    by_contra! l
    apply Tall.excludes _ h
    refine ⟨fun x a => typein r x = a,fun _ k => typein_surj _ (k.trans_le l),?_⟩
    rintro x _ rfl a ha
    obtain ⟨y,e⟩ := typein_surj r (ha.trans (typein_lt_type _ _))
    exact ⟨y,(typein_lt_typein _).mp (e.trans_lt ha),e⟩
  intro l
  exact ⟨_,l,typein r,typein_lt_type _,fun _ _ e => (typein_lt_typein _).mpr e⟩

abbrev tensor (r s : Rel) : Rel := fun i j => r i.unpair.1 j.unpair.1 ∧ s i.unpair.2 j.unpair.2

theorem Tall.tensor (u : Tall r) (v : Tall s) : Tall (R5KUB.tensor r s) := by
  obtain ⟨C,c,h⟩ := u
  obtain ⟨D,d,k⟩ := v
  refine ⟨fun x a => C x.unpair.1 a ∧ D x.unpair.2 a,?_,?_⟩
  · intro a l
    obtain ⟨x,p⟩ := c a l
    obtain ⟨y,q⟩ := d a l
    exact ⟨Nat.pair x y,by simpa using And.intro p q⟩
  rintro x b ⟨p,q⟩ a l
  obtain ⟨y,e,f⟩ := h _ _ p a l
  obtain ⟨z,i,j⟩ := k _ _ q a l
  exact ⟨Nat.pair y z,by simpa [R5KUB.tensor] using And.intro (And.intro e i) (And.intro f j)⟩

end R5KUB
