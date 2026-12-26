import R5UpperSeedsGuard

/-! Internal, possibly nonstandard, form of the cofinality argument. -/
set_option autoImplicit false
namespace R5UpperSeeds
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Sentence OmegaY.PTO.Gap
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic R5AdmissibleDomain

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop}

/-- A definable nonempty set without a minimum in an internal linear order
is unbounded in the model's *numerical* order. -/
theorem unbounded (A : Geo.Model N) {p : N → Prop} {r : N → N → Prop}
    (hp : Geo.Ad A p) (hr : Geo.Bin A r) (ne : ∃ x, p x)
    (irr : ∀ x, p x → ¬r x x)
    (tr : ∀ x y z, p x → p y → p z → r x y → r y z → r x z)
    (live : ∀ y, p y → ∃ x, p x ∧ r x y) (b : N) : ∃ y, p y ∧ b ≤ y := by
  let pred (i : N) := (∃ x, x < i ∧ p x) →
    ∃ x, (x < i ∧ p x) ∧ ∀ y, y < i → p y → ¬r y x
  have ad : Geo.Ad A pred := by
    refine (A.ex (p := fun i x => x < i ∧ p x)
      (fun hi hx => (hx.lt hi).and (hp.subst hx))).imp ?_
    refine A.ex (p := fun i x => (x < i ∧ p x) ∧ ∀ y, y < i → p y → ¬r y x) ?_
    intro i x hi hx
    refine ((hx.lt hi).and (hp.subst hx)).and ?_
    exact A.all (p := fun t y => y < i t → p y → ¬r y (x t))
      (fun ht hy => (hy.lt (hi.comp ht)).imp ((hp.subst hy).imp (hr hy (hx.comp ht)).neg))
  have all : ∀ i, pred i := by
    apply A.ind ad
    · rintro ⟨x,h,_⟩; exact (not_lt.mpr (A.zero x) h).elim
    intro i ih h
    by_cases old : ∃ x, x < i ∧ p x
    · obtain ⟨x,⟨hx,px⟩,m⟩ := ih old
      by_cases new : p i ∧ r i x
      · refine ⟨i,⟨A.lt_next _,new.1⟩,?_⟩
        intro y hy py l
        rcases A.cleave hy with t|rfl
        · exact m y t py (tr y i x py new.1 px l new.2)
        exact irr y py l
      · refine ⟨x,⟨hx.trans (A.lt_next _),px⟩,?_⟩
        intro y hy py l
        rcases A.cleave hy with t|rfl
        · exact m y t py l
        exact new ⟨py,l⟩
    obtain ⟨x,hx,px⟩ := h
    rcases A.cleave hx with t|rfl
    · exact (old ⟨x,t,px⟩).elim
    refine ⟨x,⟨hx,px⟩,?_⟩
    intro y hy py l
    rcases A.cleave hy with t|rfl
    · exact old ⟨y,t,py⟩
    exact irr y py l
  by_contra no
  have below (x) (h : p x) := lt_of_not_ge (fun l => no ⟨x,h,l⟩)
  obtain ⟨x,hx⟩ := ne
  obtain ⟨y,⟨_,hy⟩,m⟩ := all b ⟨x,below x hx,hx⟩
  obtain ⟨z,hz,l⟩ := live y hy
  exact m z (below z hz) hz l

namespace Codes
variable (c : Codes) (R : RawModel W) (d : ℕ)

abbrev inside (W : ℕ → N → N → Prop) (d : ℕ) (x : N) := W d x x

def Guarded := ∀ i, inside W d i ↔ c.dom W i ∧ ∃ b, c.checked R i b

theorem linear (g : c.Guarded R d) :
    IsStrictTotalOrder {x // inside W d x} (fun x y => c.lt W x.val y.val) := by
  have atThree (x y z : N) (hx : inside W d x) (hy : inside W d y) (hz : inside W d z) :
      ∃ b, c.check R b x y z := by
    have h : inside W d (max x (max y z)) := by
      simp only [max_def]; split_ifs <;> assumption
    obtain ⟨_,b,u⟩ := (g _).mp h
    exact ⟨b,u x (le_max_left _ _) y (le_max_of_le_right (le_max_left _ _))
      z (le_max_of_le_right (le_max_right _ _))⟩
  have ok (x : {x // inside W d x}) := ((g _).mp x.property).1
  refine { irrefl := ?_, trans := ?_, trichotomous := ?_ }
  · intro x y a b
    obtain ⟨_,p⟩ := atThree _ _ _ x.property y.property y.property
    exact Subtype.ext (((p (ok x)).2.2 (ok y)).1 a b)
  · intro x
    obtain ⟨_,p⟩ := atThree _ _ _ x.property x.property x.property
    exact (p (ok x)).1
  · intro x y z
    obtain ⟨_,p⟩ := atThree _ _ _ x.property y.property z.property
    exact ((p (ok x)).2.2 (ok y)).2.1 (ok z)


/-- Start at the actual empty history of this seed. Follow a chain of
noncanonical histories covering counterexamples to domain induction. -/
theorem orbit (g : c.Guarded R d) {p : N → Prop} (ap : Geo.Ad R.M p)
    (ne : ∃ x, p x) (inc : ∀ x, p x → inside W d x)
    (live : ∀ y, p y → ∃ x, p x ∧ c.lt W x y) :
    ∃ f, Geo.Fn R.M f ∧ f 0 = num R.toRaw c.start ∧ ∀ i, c.step W (f i) (f (R.M.S i)) := by
  let l := c.linear R d g
  have big := unbounded R.M ap (R.relation (indexOf c.r)) ne
    (fun x hx => l.irrefl ⟨x,inc _ hx⟩)
    (fun x y z a b e => l.trans ⟨x,inc _ a⟩ ⟨y,inc _ b⟩ ⟨z,inc _ e⟩) live
  let Q (z : N) := ∃ y, p y ∧ c.cover W y z
  have aq : Geo.Ad R.M Q := R.M.ex (p := fun z y => p y ∧ c.cover W y z)
    (fun hz hy => (ap.subst hy).and (R.relation _ hy hz))
  have start : Q (num R.toRaw c.start) := by
    obtain ⟨x,hx⟩ := ne
    obtain ⟨a,b,h⟩ := (g _).mp (inc _ hx)
    exact ⟨x,hx,(h x le_rfl x le_rfl x le_rfl a).2.1⟩
  have advance : ∀ z, Q z → ∃ t, c.step W z t ∧ Q t := by
    rintro z ⟨y,py,cy⟩
    obtain ⟨x,px,r⟩ := live y py
    obtain ⟨i,pi,m⟩ := big (max x (max y z))
    obtain ⟨_,b,h⟩ := (g _).mp (inc _ pi)
    obtain ⟨a,u⟩ := max_le_iff.mp m
    obtain ⟨v,w⟩ := max_le_iff.mp u
    have check := h x a y v z w ((g _).mp (inc x px)).1
    obtain ⟨t,_,st,cx⟩ := (check.2.2 ((g _).mp (inc y py)).1).2.2 r cy
    exact ⟨t,st,x,px,cx⟩
  obtain ⟨f,hf,s,_,h⟩ := R.M.orbit aq (R.relation _) advance start
  exact ⟨f,hf,s,h⟩
end Codes
end

namespace Codes
variable (c : Codes)

/-- A single real of M codes the entire function on the numbers of M. -/
def Run {M : Model} (G : Local.Ground M) :=
  ∃ (f : M.N → M.N) (u : M.R),
    (∀ i x, M.lower (G.pack i x) u ↔ f i = x) ∧ f G.zero = num G.ar.raw c.start ∧
    ∀ i, c.step M.pred (f i) (f (G.succ i))

def Cert (d : ℕ) := ∀ {N : Type} [LinearOrder N] [Zero N]
  {W : ℕ → N → N → Prop} (R : RawModel W), c.Guarded R d

variable {d : ℕ} {M : Model}

theorem run_of_failure (h : c.Cert d) (G : Local.Ground M)
    (bad : ¬ Descent.OnDomain M.pred (Reals M) (some d) (indexOf c.r)) : c.Run G := by
  letI := M.num
  unfold Descent.OnDomain at bad
  push Not at bad
  obtain ⟨Y,a,prog,x,dx,nx⟩ := bad
  let A := G.ar
  obtain ⟨ord,z,R,sets⟩ := RawModel.of_raw A.raw A.linear A.zero A.succ A.pred
    (A.model.ti_with a)
  let p (j : M.N) := inside M.pred d j ∧ ¬Y j
  have y : Geo.Ad R.M Y := by rw [Geo.Ad,sets]; exact Definable.predicate _ _
  have ad : Geo.Ad R.M p := (R.relation d R.M.idFn R.M.idFn).and y.neg
  have live : ∀ j, p j → ∃ i, p i ∧ c.lt M.pred i j := by
    intro j hj
    by_contra ex
    apply hj.2 (prog j hj.1 ?_)
    exact fun i hi r => not_not.mp (fun n => ex ⟨i,⟨hi,n⟩,r⟩)
  obtain ⟨f,hf,s,t⟩ := c.orbit R d (h R) ad ⟨x,dx,nx⟩ (fun _ u => u.1) live
  have good : Geo.Ad R.M (fun i => f (R.M.left i) = R.M.right i) :=
    (hf.comp R.M.left_fn).eq R.M.right_fn
  rw [Geo.Ad,sets] at good
  obtain ⟨u,b⟩ := A.model.closed a good
  obtain ⟨e₀,e₁,e₂⟩ := History.raw_agree A.raw R.toRaw
  refine ⟨f,u,?_,?_,?_⟩
  · intro i j
    change setOfReal M u (A.raw.pair i j) ↔ _
    simp only [b,e₂,R.p,R.M.fst,R.M.snd]
  · have eq (k) : num A.raw k = num R.toRaw k := by
      induction k with
      | zero => exact e₀
      | succ k ih => rw [num,num,ih,e₁]
    change f A.raw.zero = num A.raw _
    rw [eq,e₀,R.z,s]
  · change ∀ i, c.step M.pred (f i) (f (A.raw.S i))
    rw [e₁,R.s]
    exact t

/-- An actual derivation by completeness, with no additional true-number axioms. -/
theorem proves (h : c.Cert d)
    (stop : ∀ (M : Model) (G : Local.Ground M), RealClock.Scheme G → HasW G → ¬ c.Run G) :
    Proves (some d) (indexOf c.r) := by
  apply (semantics (.low (embed (Descent.declaredWO (some d) (indexOf c.r)) id id))).mpr
  intro M G a w ρ
  letI := M.num
  apply (embed_eval _ _ _ _).mpr
  apply (Descent.declared_real G.ar.model _ _).mpr
  obtain ⟨Y,y⟩ := G.ar.model.existsSet
  obtain ⟨ord,z,R,_⟩ := RawModel.of_raw G.ar.raw G.ar.linear G.ar.zero G.ar.succ G.ar.pred
    (G.ar.model.ti_with y)
  exact ⟨c.linear R d (h R),not_not.mp fun bad => stop M G a w (c.run_of_failure h G bad)⟩

end Codes
end R5UpperSeeds
