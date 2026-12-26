import R5TranslateLeavesRange

/-! 从有限燃料触发的方程到原 `runIndex` 的图方程。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TranslateLeaves
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R5UpperTranslation R5UpperKB.Machine
noncomputable section
variable {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop} (R : RawModel W)
local notation "M" => RawModel.standardModel

/-- 数值构造子严格沿用 `Code.encodeCode`，`runIndex` 仍为原 `equalCode` 包装。 -/
def P (c d : α) := (pairC T.id.l T.id.r).get R (R.pair c d)
def C (c d : α) := (compC T.id.l T.id.r).get R (R.pair c d)
def I (c d : α) := (precC T.id.l T.id.r).get R (R.pair c d)
def S (c : α) := (searchC T.id).get R c
def name (c : α) := (idx T.id).get R c
def Graph (c x y : α) := ∃ t, Yes R D (name R c) x y t

def tuple (c d x i y u t s : α) := R.pair (R.pair (R.pair c d) (R.pair x i))
  (R.pair (R.pair y u) (R.pair t s))

def Local (c d x i y u t s : α) :=
  let G := Graph R
  let H := fun a b e => Yes R D (name R a) b e t
  let K := fun a b e => Yes R D (name R a) b e s
  let p := R.pair x i
  let q := R.pair x (R.S i)
  let r := I R c d
  let j := S R c
  ((H c x y ∧ K c x u) → y = u) ∧
  (∃ v, G (plainP.val R c) x v) ∧
  (Yes R D c x y t → G c (R.pair x y) R.one) ∧
  (H c (R.pair x y) R.one → ∃ v, Yes R D c x y v) ∧
  (H (P R c d) x y → G c x (R.left y) ∧ G d x (R.right y)) ∧
  (H c x (R.left y) ∧ K d x (R.right y) → G (P R c d) x y) ∧
  (H (C R c d) x y → ∃ v, G d x v ∧ G c v y) ∧
  (H d x u ∧ K c u y → G (C R c d) x y) ∧
  (H r (R.pair x R.zero) y → G c x y) ∧
  (H c x y → G r (R.pair x R.zero) y) ∧
  (H r q y → ∃ v, G r p v ∧ G d (R.pair x (R.pair i v)) y) ∧
  (H r p u ∧ K d (R.pair x (R.pair i u)) y → G r q y) ∧
  (H j p i → G c p R.zero) ∧
  (H c p R.zero → G j p i) ∧
  (H j p y → ¬y < i) ∧
  (H j p y ∧ i < y → G j q y ∧ ∃ v, G c p v ∧ v ≠ R.zero) ∧
  (H j q y ∧ K c p u ∧ u ≠ R.zero → G j p y)

theorem name_get (a : T) (z : α) : (idx a).get R z = name R (a.get R z) := rfl
theorem pair_get (a b : T) (z : α) : (pairC a b).get R z = P R (a.get R z) (b.get R z) := by
  simp only [P,pairC,T.pair,T.l,T.r,T.id,T.s,twice,R.left_pair,R.right_pair]
theorem comp_get (a b : T) (z : α) : (compC a b).get R z = C R (a.get R z) (b.get R z) := by
  simp only [C,compC,T.pair,T.l,T.r,T.id,T.s,twice,R.left_pair,R.right_pair]
theorem prec_get (a b : T) (z : α) : (precC a b).get R z = I R (a.get R z) (b.get R z) := by
  unfold I precC; simp only [T.s,pair_get,T.l,T.r,T.id,R.left_pair,R.right_pair]
theorem search_get (a : T) (z : α) : (searchC a).get R z = S R (a.get R z) := rfl

theorem output (c x y : T) (z : α) : (out c x y).holds R z ↔
    Graph R (c.get R z) (x.get R z) (y.get R z) := out_def _ _ _ _ _

theorem local_of_cert {c d x i y u t s : α} (h : cert.holds R (tuple R c d x i y u t s)) :
    Local R c d x i y u t s := by
  have k := h.2.2.2
  simp only [laws,unary,paired,compose,recurse,search,Q.imp,Q.and,Q.ex,Q.atom,
    output,yesSome_def,hit_def,name_get,pair_get,comp_get,prec_get,search_get,
    B.and,B.neg,T.eq,T.lt,yes,T.up,T.l,T.r,T.s,T.id,T.pair,T.lit,T.use,plain,
    tuple,R.left_pair,R.right_pair] at k
  obtain ⟨⟨a,b,e,f⟩,⟨g,h⟩,⟨m,n⟩,⟨o,p,q,r⟩,w⟩ := k
  exact ⟨a,b,e,f,g,h,m,n,o,p,q,r,w⟩

/-- 不需要假设内部配对单调。 -/
theorem pair_box (hp : PairLaw R) {b : α} (big : Large R b) :
    ∃ l, Large R l ∧ ∀ x y, x ≤ l → y ≤ l → R.pair x y < b := by
  let m := R.M
  let good := fun z => ∀ w, m.left w ≤ z → m.right w ≤ z → w < b
  have a : Geo.Ad m good := m.all (p:=fun z w => m.left w ≤ z → m.right w ≤ z → w < b)
    (fun z w => ((Geo.Fn.comp m.left_fn w).le z).imp (((Geo.Fn.comp m.right_fn w).le z).imp (w.lt (m.K b))))
  have st (n : ℕ) : good (num R n) := by
    intro w l r
    rw [← R.fl] at l
    rw [← R.fr] at r
    have small {x : α} (h : x ≤ num R n) : ∃ i, x = num R i :=
      below R (n+1) (by rw [num,R.s]; exact R.M.lt_next_iff.mpr h)
    obtain ⟨i,e⟩ := small l
    obtain ⟨j,f⟩ := small r
    rw [← R.pair_unpair w,e,f,num_pair R hp]; exact big _
  obtain ⟨l,g,v⟩ : ∃ l, Large R l ∧ good l := by
    rcases spill R a st with all|⟨y,d,_,p⟩
    · exact ⟨b,big,all _⟩
    obtain ⟨l,g,h⟩ := large_before R d
    exact ⟨l,g,p _ h⟩
  refine ⟨l,g,fun x y r s => v _ ?_ ?_⟩
  · change R.M.left _ ≤ l; rwa [← R.fl,R.left_pair]
  change R.M.right _ ≤ l; rwa [← R.fr,R.right_pair]

theorem initial_laws (hp : PairLaw R) (ns : ∃ x, Large R x) :
    ∃ b, Large R b ∧ ∀ c d x i y u t s, c ≤ b → d ≤ b → x ≤ b → i ≤ b → y ≤ b → u ≤ b →
      t ≤ b → s ≤ b → Local R c d x i y u t s := by
  obtain ⟨b,m,h⟩ := initial R hp ns
  obtain ⟨a,j,g⟩ := pair_box R hp m
  obtain ⟨l,k,f⟩ := pair_box R hp j
  obtain ⟨w,v,p⟩ := pair_box R hp k
  refine ⟨w,v,fun c d x i y u t s a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ => local_of_cert R (h _ ?_)⟩
  exact (g _ _ (f _ _ (p _ _ a₁ a₂).le (p _ _ a₃ a₄).le).le
               (f _ _ (p _ _ a₅ a₆).le (p _ _ a₇ a₈).le).le).le

def Equations :=
  (∀ c x y u, Graph R c x y → Graph R c x u → y=u) ∧
  (∀ c x, ∃ y, Graph R (plainP.val R c) x y) ∧
  (∀ c x y, (∃ t, Yes R D c x y t) ↔ Graph R c (R.pair x y) R.one) ∧
  (∀ c d x y, Graph R (P R c d) x y ↔ ∃ u v,
    Graph R c x u ∧ Graph R d x v ∧ y = R.pair u v) ∧
  (∀ c d x y, Graph R (C R c d) x y ↔ ∃ u, Graph R d x u ∧ Graph R c u y) ∧
  (∀ c d x y, Graph R (I R c d) (R.pair x R.zero) y ↔ Graph R c x y) ∧
  (∀ c d x i y, Graph R (I R c d) (R.pair x (R.S i)) y ↔ ∃ v,
    Graph R (I R c d) (R.pair x i) v ∧ Graph R d (R.pair x (R.pair i v)) y) ∧
  (∀ c x i y, Graph R (S R c) (R.pair x i) y ↔
    (y = i ∧ Graph R c (R.pair x i) R.zero) ∨ (i < y ∧ Graph R (S R c) (R.pair x (R.S i)) y ∧
      ∃ v, Graph R c (R.pair x i) v ∧ v ≠ R.zero))

theorem equations (a : ∀ c d x i y u t s, Local R c d x i y u t s) : Equations R := by
  let z := R.zero
  refine ⟨?_,fun c x => (a c z x z z z z z).2.1,?_,?_,?_,?_,?_,?_⟩
  · rintro c x y u ⟨t,h⟩ ⟨s,k⟩
    exact (a c z x z y u t s).1 ⟨h,k⟩
  · intro c x y
    constructor <;> rintro ⟨t,h⟩
    · exact (a c z x z y z t z).2.2.1 h
    exact (a c z x z y z t z).2.2.2.1 h
  · intro c d x y
    constructor
    · rintro ⟨t,h⟩
      obtain ⟨l,r⟩ := (a c d x z y z t z).2.2.2.2.1 h
      exact ⟨_,_,l,r,(R.pair_unpair y).symm⟩
    rintro ⟨u,v,⟨t,h⟩,⟨s,k⟩,rfl⟩
    apply (a c d x z _ z t s).2.2.2.2.2.1
    rw [R.left_pair,R.right_pair]; exact ⟨h,k⟩
  · intro c d x y
    constructor
    · rintro ⟨t,h⟩
      exact (a c d x z y z t z).2.2.2.2.2.2.1 h
    rintro ⟨u,⟨t,h⟩,⟨s,k⟩⟩
    exact (a c d x z y u t s).2.2.2.2.2.2.2.1 ⟨h,k⟩
  · intro c d x y
    constructor <;> rintro ⟨t,h⟩
    · exact (a c d x z y z t z).2.2.2.2.2.2.2.2.1 h
    exact (a c d x z y z t z).2.2.2.2.2.2.2.2.2.1 h
  · intro c d x i y
    constructor
    · rintro ⟨t,h⟩
      exact (a c d x i y z t z).2.2.2.2.2.2.2.2.2.2.1 h
    rintro ⟨u,⟨t,h⟩,⟨s,k⟩⟩
    exact (a c d x i y u t s).2.2.2.2.2.2.2.2.2.2.2.1 ⟨h,k⟩
  intro c x i y
  have search (u t s) := (a c z x i y u t s).2.2.2.2.2.2.2.2.2.2.2.2
  constructor
  · rintro ⟨t,h⟩
    have j := search z t z
    rcases lt_or_eq_of_le (le_of_not_gt (j.2.2.1 h)) with lt|rfl
    · exact .inr ⟨lt,j.2.2.2.1 ⟨h,lt⟩⟩
    exact .inl ⟨rfl,j.1 h⟩
  rintro (⟨rfl,⟨t,h⟩⟩|⟨_,⟨t,h⟩,u,⟨s,k⟩,n⟩)
  · exact (search z t z).2.1 h
  exact (search u t s).2.2.2.2 ⟨h,k,n⟩

theorem full_graph (h : Full R) : Equations R :=
  equations R (fun _ _ _ _ _ _ _ _ => local_of_cert R (h _))

end
end R5TranslateLeaves
