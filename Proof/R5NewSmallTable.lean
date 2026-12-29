import R5NewSmallMaps
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewClock.Proof.Low.Small
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation
open R5TranslateVerified (Eqn Rel Con)
open R5NewAtoms
variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    {D : Basis M} [OrderedBasis D] {W : Scope D} (A : Frame W)
    {X : Type} {τ : Input D X} {f g i z : X → Obj D}
open R5TranslateLow (allAt)

def body (a : Obj D) := node R A a (atom R A) (fun _ => shift R A)

variable {R A} {a b g y z t : Obj D} {p : Args D} {B : Bool → Obj D}
    (S : SpaceOf R A a b) (e : Equations R a g (atom R A p) (fun _ => shift R A))
    (h : MapOn (omegaObj D) (base R A t) (origin p))

include S in
theorem rule : Truth.Rule W (argsInput D) (body R A a) :=
  node_rule R A S.maps.1 (atom_plain R A) (fun _ => shift_plain R A)

theorem decompose {v : Obj D} (q : mem v (base R A t)) : ∃ k x, v=pair k x := by
  simp only [base,mem_cat,mem_block] at q
  rcases q with ⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> exact ⟨_,_,rfl⟩

include S e h

theorem equality (l : mem y a) (i j : M.N) {u v : Obj D} (m : mem u (base R A t))
    (n : mem v (base R A t)) (r : look R p y (natObj D i) u) (s : look R p y (natObj D j) v) :
    Sat D g (Eqn R i j) y ↔ u=v := by
  obtain ⟨k,x,rfl⟩ := decompose m
  obtain ⟨q,w,rfl⟩ := decompose n
  refine (e.atomic 0 (by decide) (R.pair i j) _ l).trans ((atom_eqn R A p i j y).trans ?_)
  rw [fetch_at S h l r,fetch_at S h l s,pair_eq]

theorem relation (l : mem y a) (k i j : M.N) {u v : Obj D} (m : mem u (base R A t))
    (n : mem v (base R A t)) (r : look R p y (natObj D i) u) (s : look R p y (natObj D j) v) :
    Sat D g (Rel R k i j) y ↔ V R A t (natObj D k) u v := by
  obtain ⟨d,x,rfl⟩ := decompose m
  obtain ⟨q,w,rfl⟩ := decompose n
  refine (e.atomic 1 (by decide) (R.pair k (R.pair i j)) _ l).trans ((atom_relation R A p k i j y).trans ?_)
  rw [fetch_at S h l r,fetch_at S h l s,test_iff R A m n]

theorem quantified (l : mem y a) (j : ℕ) (i q : M.N) :
    Sat D g (allAt R j i q) y ↔ ∀ v, mem v (low R A) → V R A t (natObj D (num R j)) v v →
      ∀ z, WriteAt R A a y i v z → Sat D g q z := by
  let c := Rel R (num R j) i i
  let d := imp R c q
  have step {v z : Obj D} (m : mem v (low R A)) (w : WriteAt R A a y i v z) :
      Sat D g d z ↔ (V R A t (natObj D (num R j)) v v → Sat D g q z) := by
    have r := (keep S p w).2.1
    have n : mem v (base R A t) := by
      rw [low,mem_cat] at m
      rw [base,mem_cat,mem_cat]
      exact m.imp_right Or.inl
    have a := w.2.1
    rw [show d = imp R (Rel R (num R j) i i) q from rfl,imp,e.negation _ _ a,
      e.conjunction _ _ _ a,e.negation _ _ a,relation S e h a _ _ _ n n r r]
    tauto
  change Sat D g (neg R (ex R (tag false) i (neg R d))) y ↔ _
  rw [e.negation _ _ l,e.quantifier _ _ _ _ l]
  constructor
  · intro k v m b z w
    apply (step m w).mp _ b
    by_contra f
    exact k ⟨_,w.2.1,w.2.2.1,(e.negation _ _ w.2.1).mpr f⟩
  rintro k ⟨z,n,u,v⟩
  obtain ⟨x,m,r⟩ := u.1
  have w : WriteAt R A a y i x z := ⟨l,n,u,r⟩
  exact (e.negation _ _ n).mp v ((step m w).mpr fun b => k _ m b z w)

def table (S : SpaceOf R A a b) (e : Equations R a g (atom R A p) (fun _ => shift R A))
    (h : MapOn (omegaObj D) (base R A t) (origin p)) (w : W.has t)
    (d : B false = base R A t) (r : Active W (argsInput D) p) (u : W.has g) :
    Table (R5NewAtoms.tags R A w d) where
  a := a
  g := g
  look := look R p
  has := S.maps.1
  truth := u
  plain := look_plain R A r
  write := WriteAt R A a
  keep j := by
    obtain ⟨l,k,f⟩ := keep S p j
    exact ⟨l,k,fun _ a _ _ => f _ a _⟩
  number _ l i n := write S l i ((low_iff R A _).mpr (.inl ⟨n,rfl⟩))
  real _ l i x := write S l i ((low_iff R A _).mpr (.inr ⟨x,rfl⟩))
  eq _ l i j _ _ m n := equality S e h l i j (d ▸ m) (d ▸ n)
  rel _ l k i j _ _ m n := relation S e h l k i j (d ▸ m) (d ▸ n)
  neg _ l q := e.negation q _ l
  conj _ l q r := e.conjunction q r _ l
  num _ l i q := by
    rw [quantified S e h l]
    refine ⟨fun f n => f _ ((low_iff R A _).mpr (.inl ⟨n,rfl⟩))
      ((gateN R A _).mpr ⟨n,rfl⟩),?_⟩
    intro f v _ k
    obtain ⟨n,rfl⟩ := (gateN R A _).mp k
    exact f n
  set _ l i q := by
    rw [quantified S e h l]
    refine ⟨fun f x => f _ ((low_iff R A _).mpr (.inr ⟨x,rfl⟩))
      ((gateX R A _).mpr ⟨x,rfl⟩),?_⟩
    intro f v _ k
    obtain ⟨x,rfl⟩ := (gateX R A _).mp k
    exact f x

end R5NewClock.Proof.Low.Small
