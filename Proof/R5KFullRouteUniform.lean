import R5KFullRouteMenu
import R5KFullRouteErase

/-! If the total menu at each state is finite even before the input
number is known, only a finite declared order is handled. -/
set_option autoImplicit false
noncomputable section
namespace R5KFullRoute
open R5KLowerRestart R5KLowerRestart.Route R5KLowerRestart.FairRun
open Ordinal OmegaY.PTO.Gap
open scoped Classical
variable {Q : Declared.Order} {M : Menu Q} {u : Cell}

def Stable (M : Menu Q) (x : Row Q) (v : Cell) := ∀ n, Accept M n x v

def Large (M : Menu Q) (v : Cell) := ∀ n : ℕ, ∃ x, n ≤ rank Q x ∧ Stable M x v

def Fixed (M : Menu Q) := ∀ u, ∃ S : Finset Cell, ∀ x, M u x ⊆ S

theorem extract (t : Fixed M) (h : ∀ n : ℕ, ∃ x, n ≤ rank Q x ∧ Answer M u x (Stable M x)) :
    ∃ v : Cell, Drop u.1 u.2 v.1 v.2 ∧ Large M v := by
  obtain ⟨S,f⟩ := t u
  by_contra d
  have fail (v : Cell) : ∃ n : ℕ, Drop u.1 u.2 v.1 v.2 → ∀ x, Stable M x v → rank Q x < n := by
    by_contra! k
    exact d ⟨v,(k 0).1,fun n => by obtain ⟨x,w,l⟩ := (k n).2; exact ⟨x,l,w⟩⟩
  choose b lt using fail
  obtain ⟨x,k,v,m,r,w⟩ := h (S.sup b)
  exact (lt v r x w).not_ge ((Nat.cast_le.mpr (Finset.le_sup (f := b) (f x m))).trans k)

theorem Large.next (t : Fixed M) (a : Large M u) :
    ∃ v : Cell, Drop u.1 u.2 v.1 v.2 ∧ Large M v := by
  letI := Q.wo
  apply extract t
  intro n
  obtain ⟨x,l,h⟩ := a (n+1)
  have lt : (n : Ordinal.{0}) < rank Q x := (Nat.cast_lt.mpr (Nat.lt_succ_self n)).trans_le l
  obtain ⟨y,e⟩ := typein_surj (Prior Q) (lt.trans (typein_lt_type _ _))
  have r : Prior Q y x := (typein_lt_typein _).mp (e.trans_lt lt)
  refine ⟨y,e.ge,select ?_⟩
  intro i
  obtain ⟨v,p,q,k⟩ := h (i+y.val+1) y (by omega) r
  exact ⟨v,p,q,restrict (by omega) k⟩

theorem short (o : OrderD) (t : Fixed M) (p : Tests M) : Q.otp < omega0 := by
  letI := Q.wo
  by_contra! hi
  have init (n : ℕ) : ∃ x, n ≤ rank Q x ∧ Answer M (initial,1) x (Stable M x) := by
    obtain ⟨x,e⟩ := typein_surj (Prior Q) ((natCast_lt_omega0 n).trans_le hi)
    refine ⟨x,e.ge,select ?_⟩
    intro i
    obtain ⟨v,m,r,k⟩ := p (i+x.val+1) x (by omega)
    exact ⟨v,m,r,restrict (by omega) k⟩
  let S : Set D := {x | ∃ (u : Cell) (z : ℕ → X), Realized u.1 z ∧
    u.2 < u.1.width ∧ Large M u ∧ z u.2 = x.val}
  have use : S.Nonempty := by
    obtain ⟨u,d,a⟩ := extract t init
    obtain ⟨l,z,m,h⟩ := d.sound fair launch (by decide)
    exact ⟨⟨_,h⟩,u,z,m,l,a,rfl⟩
  obtain ⟨x,⟨u,z,m,l,a,e⟩,k⟩ := o.wf.has_min S use
  obtain ⟨v,d,s⟩ := a.next t
  obtain ⟨j,w,h,r⟩ := d.sound fair m l
  exact k ⟨_,(r.trans_eq e).trans x.property⟩ ⟨v,w,h,j,s,rfl⟩ (r.trans_eq e)

/-- One output per actual request is enough, provided that it may depend
on the requested row. Responses need only be available on reachable cells. -/
theorem singleton (h : Handles Q) : ∃ M : Menu Q, Tests M ∧ ∀ u x, (M u x).card = 1 := by
  obtain ⟨R,d⟩ := h
  let ok (u : Cell) (x : Row Q) (v : Cell) := Drop u.1 u.2 v.1 v.2 ∧ R x v.1 v.2
  have one (u : Cell) (x : Row Q) : ∃ v, (∃ w, ok u x w) → ok u x v := by
    by_cases k : ∃ v, ok u x v
    · exact ⟨k.choose,fun _ => k.choose_spec⟩
    exact ⟨u,fun e => (k e).elim⟩
  choose f pf using one
  let M : Menu Q := fun u x => {f u x}
  have aux (n) (x : Row Q) (u : Cell) (k : R x u.1 u.2) (l : u.2 < u.1.width)
      (z : ℕ → X) (a : Realized u.1 z) : Accept M n x u := by
    induction n generalizing x u z with
    | zero => trivial
    | succ n ih =>
      intro y _ b
      obtain ⟨H,j,t,r⟩ := d.step k l y b
      obtain ⟨g,w⟩ := pf u y ⟨(H,j),t,r⟩
      obtain ⟨v,z',m,_⟩ := g.sound fair a l
      exact ⟨_,Finset.mem_singleton_self _,g,ih _ _ w v z' m⟩
  refine ⟨M,?_,fun _ _ => Finset.card_singleton _⟩
  intro n x _
  obtain ⟨H,j,t,r⟩ := d.start x
  obtain ⟨g,w⟩ := pf (initial,1) x ⟨(H,j),t,r⟩
  obtain ⟨v,z,m,_⟩ := g.sound fair launch (by decide)
  exact ⟨_,Finset.mem_singleton_self _,g,aux n x _ w v z m⟩

theorem fixed_iff (o : OrderD) : (∃ M : Menu Q, Tests M ∧ Fixed M) ↔ Q.otp < omega0 := by
  letI := Q.wo
  constructor
  · rintro ⟨_,h,a⟩; exact short o a h
  intro l
  obtain ⟨n,e⟩ := lt_omega0.mp l
  obtain ⟨G,i,v,k⟩ := free_start n
  let M : Menu Q := fun u _ => {(G,i),(u.1,u.2-1)}
  have enough (m j : ℕ) (x : Row Q) (p : rank Q x ≤ j) : Accept M m x (G,j) := by
    induction m generalizing j x with
    | zero => trivial
    | succ m ih =>
      intro y _ r
      have a : rank Q y < j := ((typein_lt_typein _).mpr r).trans_le p
      cases j with
      | zero => simp at a
      | succ j =>
        rw [Nat.cast_succ] at a
        exact ⟨(G,j),by simp [M],.stop (Nat.lt_succ_self j),ih j y (Order.lt_succ_iff.mp a)⟩
  refine ⟨M,?_,fun u => ⟨{(G,i),(u.1,u.2-1)},fun _ => Finset.Subset.refl _⟩⟩
  exact fun m x _ => ⟨(G,i),by simp [M],k,enough m i x
    (((typein_lt_type (Prior Q) x).trans_eq e).le.trans (Nat.cast_le.mpr v))⟩

#print axioms fixed_iff
#print axioms singleton
end R5KFullRoute
