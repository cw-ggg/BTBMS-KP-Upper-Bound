import R5NewSmallTable

/-! 对所有原始翻译码同时选定截断。 -/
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
variable (H : Ground A.view) {K : Space D} {t u : Obj D}

def query (a b : Obj D) (p : Params D) (c : M.N) :=
  Truth.readAt W a b (body R A a) (p,natObj D c)

def Ready (t : Obj D) := ∃ a b, SpaceOf R A a b ∧
  ∀ p, WithinSet t (source D) p → ∀ c : M.N,
    (∀ J, J = omegaObj D ∨ J = A.set → ∃ o, mem o t ∧ Sub o J ∧
      ∀ y, mem y J → (mem y o ↔ query R A a b p c b b y)) ∧
    ∀ I E, Cut.Clock A H t I E → ∃ f, A.region t f ∧ ∀ i, A.view.upper i I →
      ∃ h, A.region t h ∧ RealClock.Restricts H I E f i h ∧ ∀ y,
        H.edge f i y ↔ query R A a b p c h.val i.val y.val

theorem prepare (s : Prepared W 1 K) (h : W.has u) :
    ∃ t, Cut.Hull A H K u t ∧ Ready R A H t := by
  obtain ⟨a,b,k⟩ := space R A s
  obtain ⟨t,e,_,d⟩ := Truth.codes A H s k.maps.1 (Scope.down k.maps.1 k.start) h
    (Packs.one D).up.up.up.up (rule k)
  exact ⟨t,e,a,b,k,d⟩

variable {R A H} {B F : Bool → Obj D} {y a b : Obj D}

theorem in_base (h : Cut.Hull A H K u t) (m : mem y (base R A t)) : mem y t := by
  have n (j) : mem (label R D j) t := h.base.1 _ (nat_mem D _)
  rcases (mem_base R A h.rich.has y).mp m with ⟨i,rfl⟩|⟨x,rfl⟩|⟨f,k,rfl⟩
  · exact h.rich.pair _ _ (n 0) (h.base.1 _ (nat_mem D i))
  · exact h.rich.pair _ _ (n 1) (h.base.2 _ x.property)
  exact h.rich.pair _ _ (n 2) k

theorem capture (h : Cut.Hull A H K u t) (P : Pool W B F) (d : B false = base R A t)
    (m : mem y (Pool.domain F)) : ∃ r, mem r t ∧ MapOn (omegaObj D) (base R A t) r ∧
    ∀ i v, Pool.look F false y i v ↔ At r i v := by
  obtain ⟨r,k,q,l,rfl⟩ := (mem_product _ _ _).mp m
  obtain ⟨z,w⟩ := ((P.maps false).2 _).mp q
  rw [d] at w
  refine ⟨r,h.rich.count r z (w.cover A.nums.omega z) ?_,w,fun _ _ => Pool.look_pair q l false⟩
  intro x c
  obtain ⟨i,n,v,b,rfl⟩ := w.1 _ c
  exact h.rich.pair _ _ (h.base.1 _ n) (in_base h b)

def pack (R : RawModel M.pred) (r : Obj D) (h i x : M.N) (j : ℕ) : Params D :=
  ((((r,natObj D h),natObj D i),natObj D x),label R D j)

theorem inside (h : Cut.Hull A H K u t) (m : mem y t) (r i x : M.N) (j : ℕ) :
    WithinSet t (source D) (pack R y r i x j) := by
  have n (v) := h.base.1 _ (nat_mem D v)
  exact ((((WithinSet.one m).bind (n r)).bind (n i)).bind (n x)).bind (n (num R j))

variable (s : Schemas W 1) (w : W.has t) (d : B false = base R A t)
    (S : SpaceOf R A a b)
include s S in
theorem realize {p : Params D} (h : MapOn (omegaObj D) (base R A t) p.1.1.1.1)
    (m : WithinSet t (source D) p) {r i x : Obj D} (hr : W.has r) (hi : W.has i) (hx : W.has x)
    (c : M.N) : ∃ T : Table (R5NewAtoms.tags R A w d), mem b T.a ∧
      (query R A a b p c r i x ↔ Sat D T.g c b) ∧
      ∀ j, Here j → ∀ v, mem v (B false) → override R (((p,r),i),x) j v → T.look b j v := by
  have act := (((m.active w).extra hr).extra hi).extra hx
  obtain ⟨g,hg,sh,eq⟩ := Grammar.build R A s S.maps.1 (atom_plain R A)
    (fun _ => shift_plain R A) act
  refine ⟨table S eq h w d act hg,S.start,Truth.exact_value A.nums S.maps.1 (rule S) act hg sh _ _,?_⟩
  intro j l v n f
  obtain ⟨u,k,rfl⟩ := decompose (show mem v (base R A t) from d ▸ n)
  exact (look_iff R _ _ _ _ _).mpr (.inr ⟨S.empty _ l,f⟩)

end R5NewClock.Proof.Low.Small
