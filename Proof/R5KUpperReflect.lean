import R5KUpperBase

/-! Positive reflection from local rules. Induction runs on the *collapsed*
key. No global well-order of all heights or even all keys is needed. -/
set_option autoImplicit false
namespace R5KUpper
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic R4Forest
variable {X J H : Type} [LinearOrder J] [LinearOrder H]
  {V : Relation X} {b : X → J} {C : Scale J H} {R : Records X J H}
  {h : H} {s i j : J} {Γ : Seq X}

def Holds (V : Relation X) (b : X → J) (i : J) : Pos X → Prop
  | .small p => p
  | .witness D => ∃ u, b u < i ∧ D u
  | .family a D => ∀ x, Mem V x a → ∃ y, b y < i ∧ D x y

def TrueAt (V : Relation X) (b : X → J) (i : J) (Γ : Seq X) : Prop :=
  ∃ p ∈ Γ, Holds V b i p

theorem Holds.mono {p : Pos X} (lt : i < j) (t : Holds V b i p) : Holds V b j p := by
  cases p with
  | small => exact t
  | witness => obtain ⟨u,m,q⟩ := t; exact ⟨u,m.trans lt,q⟩
  | family =>
    intro x m
    obtain ⟨u,k,q⟩ := t x m
    exact ⟨u,k.trans lt,q⟩

theorem Fits.lt {u : J} (cover : C.covers h s) (below : i < C.key h s)
    (f : Fits C.L i u) : u < C.key h s := by
  obtain ⟨n,l⟩ := f
  apply lt_of_le_of_lt l
  clear l
  induction n with
  | zero => exact below
  | succ n ih => rw [Function.iterate_succ_apply']; exact C.closed cover ih

theorem Layers.exact (layers : Layers V b C R) (birth : Birth V b) (p : R h s Γ) :
    ∃ z, b z = C.key h s ∧ ∀ y, Mem V y z ↔ b y < C.key h s := by
  obtain ⟨z,k,e⟩ := layers p
  exact ⟨z,le_antisymm k (not_lt.mp fun l => lt_irrefl _ (birth ((e z).mpr l))),e⟩

/-- All nodes with the same key are treated together. A rank-one cut uses
only the inversion at the particular witness supplied by its positive side. -/
theorem reflect (birth : Birth V b) (layers : Layers V b C R) (rules : Reads V b C R)
    (p : R h s Γ) (acc : Acc (· < ·) (C.key h s)) : TrueAt V b (C.key h s) Γ := by
  suffices ∀ j : J, Acc (· < ·) j → ∀ g t Δ, R g t Δ → C.key g t = j → TrueAt V b j Δ from
    this _ acc _ _ _ p rfl
  intro j good
  induction good with
  | intro j _ ih =>
    intro g t Δ recd eq
    subst j
    have cov := rules.covered recd
    have lo := C.above cov
    have down {a : J} {Ω : Seq X} (lt : a < C.key g t) (n : Next C R g a Ω) :
        ∃ k, k < C.key g t ∧ TrueAt V b k Ω ∧ ∃ z, b z = k ∧ ∀ y, Mem V y z ↔ b y < k := by
      obtain ⟨v,w,sm,fit,sub⟩ := n
      have dec := C.compare (rules.covered sub) cov sm (fit.lt cov lt)
      exact ⟨_,dec,ih _ dec v w Ω sub rfl,layers.exact birth sub⟩
    by_contra fail
    have added {a : J} {q : Pos X} (lt : a < C.key g t) (n : Next C R g a (insert q Δ)) :
        ∃ k, k < C.key g t ∧ Holds V b k q ∧ ∃ z, b z = k ∧ ∀ y, Mem V y z ↔ b y < k := by
      obtain ⟨k,l,⟨r,m,e⟩,z⟩ := down lt n
      rcases Set.mem_insert_iff.mp m with rfl|mem
      · exact ⟨k,l,e,z⟩
      exact (fail ⟨_,mem,e.mono l⟩).elim
    cases rules.step recd with
    | initial m hp => exact fail ⟨_,m,hp⟩
    | rep n =>
      obtain ⟨_,l,⟨_,m,q⟩,_⟩ := down lo n
      exact fail ⟨_,m,q.mono l⟩
    | choose m fit n =>
      obtain ⟨_,_,q,_⟩ := added lo n
      exact fail ⟨_,m,_,fit.lt cov lo,q⟩
    | split m a n =>
      apply fail
      refine ⟨_,m,fun x e => ?_⟩
      obtain ⟨_,l,q,_⟩ := added (max_lt lo ((birth e).trans_le a |>.trans lo)) (n x e)
      exact q.mono l
    | gather m n =>
      obtain ⟨_,l,q,z,bz,mem⟩ := added lo n
      apply fail
      refine ⟨_,m,z,bz.trans_lt l,fun x e => ?_⟩
      obtain ⟨y,k,d⟩ := q x e
      exact ⟨y,(mem y).mpr k,d⟩
    | cut₀ p u v =>
      obtain ⟨_,_,yes,_⟩ := added lo u
      obtain ⟨_,_,no,_⟩ := added lo v
      exact no yes
    | cut₁ D u v =>
      obtain ⟨_,l,⟨x,k,yes⟩,_⟩ := added lo u
      obtain ⟨_,_,no,_⟩ := added (max_lt lo (k.trans l)) (v x)
      exact no yes

theorem root_of_record {Q : Declared.Order} (birth : Birth V b) (layers : Layers V b C R)
    (rules : Reads V b C R) (p : R h s (target V Q)) (acc : Acc (· < ·) (C.key h s)) :
    ∃ z, b z < C.key h s ∧ root V Q z := by
  obtain ⟨p,m,t⟩ := reflect birth layers rules p acc
  obtain rfl := Set.mem_singleton_iff.mp m
  exact t

#print axioms reflect
#print axioms root_of_record
end R5KUpper
