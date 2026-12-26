import R5TranslatePoolEnv

/-! 一次有界查询只读严格较小的原码。关系原子的局部读法作为单独参数。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef Parse
namespace R5TranslatePool
noncomputable section
variable {U : Type} {T : Relation U}

structure AtomRule (T : Relation U) where
  read : U → U → U → U → U → Prop
  test : ∀ {X : Type} {Γ : Set (X → U)} {n a i j f : X → U},
    Term Γ n → Term Γ a → Term Γ i → Term Γ j → Term Γ f →
    Def T Γ (fun z => read (n z) (a z) (i z) (j z) (f z))

structure Params (T : Relation U) where
  H : Core T
  c : U
  d : U
  l : U
  r : U
  num : ℕ → U
  rel : AtomRule T

namespace Params
variable (P : Params T)

def HeadTag (t : ℕ) (f n u : U) := ∃b, Mem T b P.c ∧ Graph.Pair T f n b ∧
  Graph.Pair T b (P.H.numeral_exists t).choose u

def Pack (n A B f x : U) := ∃p, Mem T p P.c ∧ ∃q, Mem T q P.c ∧
  Graph.Pair T p n f ∧ Graph.Pair T q A B ∧ Graph.Pair T x p q

def Hit (g k n A B f : U) := Mem T f P.d ∧ (∃b, Mem T b P.c ∧ Graph.Pair T f n b) ∧
  ∃x, Mem T x P.c ∧ P.Pack n A B f x ∧ Graph.Entry T g k x

def SubHit (g k j n A B f : U) := Mem T j P.H.omega ∧ Mem T j k ∧ P.Hit g j n A B f

def VarAtom (t : ℕ) (n A B a b f : U) := ∃i, Mem T i n ∧ Graph.Entry T A a i ∧
  ∃j, Mem T j n ∧ Graph.Entry T B b j ∧ ∃u, Mem T u P.c ∧
  P.HeadTag t f n u ∧ Graph.Pair T u i j

def RelAtom (n A a b f : U) := ∃p, Mem T p P.H.omega ∧ Graph.Entry T P.l b p ∧
  ∃q, Mem T q P.H.omega ∧ Graph.Entry T P.r b q ∧ ∃i, Mem T i n ∧ Graph.Entry T A p i ∧
  ∃j, Mem T j n ∧ Graph.Entry T A q j ∧ P.rel.read n a i j f

def Neg (g k n A B u f : U) := ∃p, Mem T p P.d ∧ P.HeadTag 2 f n p ∧ P.SubHit g k u n A B p

def Both (g k n A B a b f : U) := ∃u, Mem T u P.c ∧ P.HeadTag 3 f n u ∧
  ∃p, Mem T p P.d ∧ ∃q, Mem T q P.d ∧ Graph.Pair T u p q ∧
  P.SubHit g k a n A B p ∧ P.SubHit g k b n A B q

def Bind (s : Bool) (g k n A B a b f : U) := ∃m, Mem T m P.H.omega ∧ Check.Succ T n m ∧
  ∃C, Mem T C P.c ∧ Swap T P.H.omega (if s then B else A) a n C ∧
  ∃p, Mem T p P.d ∧ P.HeadTag 4 f n p ∧ P.SubHit g k b m (if s then A else C) (if s then C else B) p

def PoolBranch (g k n A B t u a b f : U) :=
  (t=P.num 0 → P.VarAtom 0 n A A a b f) ∧
  (t=P.num 1 → P.RelAtom n A a b f) ∧
  (t=P.num 2 → P.VarAtom 1 n A B a b f) ∧
  (t=P.num 3 → P.Neg g k n A B u f) ∧
  (t=P.num 4 → P.Both g k n A B a b f) ∧
  (t=P.num 5 → P.Bind false g k n A B a b f) ∧
  (t=P.num 6 → P.Bind true g k n A B a b f)

def Split (g k n A B f : U) := ∃t, Mem T t P.H.omega ∧ Graph.Entry T P.l k t ∧
  ∃u, Mem T u P.H.omega ∧ Graph.Entry T P.r k u ∧
  ∃a, Mem T a P.H.omega ∧ Graph.Entry T P.l u a ∧
  ∃b, Mem T b P.H.omega ∧ Graph.Entry T P.r u b ∧ P.PoolBranch g k n A B t u a b f

def Op (k x g : U) := ∃n, Mem T n P.H.omega ∧ ∃A, Mem T A P.c ∧ ∃B, Mem T B P.c ∧
  ∃f, Mem T f P.d ∧ P.Pack n A B f x ∧ P.Split g k n A B f

end Params
end
end R5TranslatePool

namespace GapStudy.Separation
open R5TranslatePool R5TranslatePool.Params
variable {U X : Type} [Nonempty U] {T : Relation U} {Γ : Set (X → U)}

omit [Nonempty U] in
theorem check_read (R : AtomRule T) {n a i j f : X → U} (p : Term Γ n) (q : Term Γ a)
    (r : Term Γ i) (s : Term Γ j) (t : Term Γ f) :
    Def T Γ (fun z => R.read (n z) (a z) (i z) (j z) (f z)) := R.test p q r s t

theorem check_Total {w n A : X → U} (a : Term Γ w) (b : Term Γ n) (c : Term Γ A) :
    Def T Γ (fun z => Total T (w z) (n z) (A z)) := by unfold R5TranslatePool.Total; kp_form

theorem check_Swap {w A i n B : X → U} (a : Term Γ w) (b : Term Γ A) (c : Term Γ i)
    (d : Term Γ n) (e : Term Γ B) : Def T Γ (fun z => Swap T (w z) (A z) (i z) (n z) (B z)) := by
  unfold Swap; kp_form

theorem check_HeadTag (P : Params T) (t : ℕ) {f n u : X → U}
    (hf : Term Γ f) (hn : Term Γ n) (hu : Term Γ u)
    : Def T Γ (fun z => P.HeadTag t (f z) (n z) (u z)) := by
  unfold HeadTag; kp_form

theorem check_Pack (P : Params T) {n A B f x : X → U}
    (hn : Term Γ n) (hA : Term Γ A) (hB : Term Γ B) (hf : Term Γ f)
    (hx : Term Γ x)
    : Def T Γ (fun z => P.Pack (n z) (A z) (B z) (f z) (x z)) := by
  unfold Pack; kp_form

theorem check_Hit (P : Params T) {g k n A B f : X → U}
    (hg : Term Γ g) (hk : Term Γ k) (hn : Term Γ n) (hA : Term Γ A)
    (hB : Term Γ B) (hf : Term Γ f)
    : Def T Γ (fun z => P.Hit (g z) (k z) (n z) (A z) (B z) (f z)) := by
  unfold Hit; kp_form

theorem check_SubHit (P : Params T) {g k j n A B f : X → U}
    (hg : Term Γ g) (hk : Term Γ k) (hj : Term Γ j) (hn : Term Γ n)
    (hA : Term Γ A) (hB : Term Γ B) (hf : Term Γ f)
    : Def T Γ (fun z => P.SubHit (g z) (k z) (j z) (n z) (A z) (B z) (f z)) := by
  unfold SubHit; kp_form

theorem check_VarAtom (P : Params T) (t : ℕ) {n A B a b f : X → U}
    (hn : Term Γ n) (hA : Term Γ A) (hB : Term Γ B) (ha : Term Γ a)
    (hb : Term Γ b) (hf : Term Γ f)
    : Def T Γ (fun z => P.VarAtom t (n z) (A z) (B z) (a z) (b z) (f z)) := by
  unfold VarAtom; kp_form

theorem check_RelAtom (P : Params T) {n A a b f : X → U}
    (hn : Term Γ n) (hA : Term Γ A) (ha : Term Γ a) (hb : Term Γ b)
    (hf : Term Γ f)
    : Def T Γ (fun z => P.RelAtom (n z) (A z) (a z) (b z) (f z)) := by
  unfold RelAtom; kp_form

theorem check_Neg (P : Params T) {g k n A B u f : X → U}
    (hg : Term Γ g) (hk : Term Γ k) (hn : Term Γ n) (hA : Term Γ A)
    (hB : Term Γ B) (hu : Term Γ u) (hf : Term Γ f)
    : Def T Γ (fun z => P.Neg (g z) (k z) (n z) (A z) (B z) (u z) (f z)) := by
  unfold Params.Neg; kp_form

theorem check_Both (P : Params T) {g k n A B a b f : X → U}
    (hg : Term Γ g) (hk : Term Γ k) (hn : Term Γ n) (hA : Term Γ A)
    (hB : Term Γ B) (ha : Term Γ a) (hb : Term Γ b) (hf : Term Γ f)
    : Def T Γ (fun z => P.Both (g z) (k z) (n z) (A z) (B z) (a z) (b z) (f z)) := by
  unfold Both; kp_form

theorem check_Bind (P : Params T) (s : Bool) {g k n A B a b f : X → U}
    (hg : Term Γ g) (hk : Term Γ k) (hn : Term Γ n) (hA : Term Γ A)
    (hB : Term Γ B) (ha : Term Γ a) (hb : Term Γ b) (hf : Term Γ f)
    : Def T Γ (fun z => P.Bind s (g z) (k z) (n z) (A z) (B z) (a z) (b z) (f z)) := by
  unfold Params.Bind; cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> kp_form

theorem check_PoolBranch (P : Params T) {g k n A B t u a b f : X → U}
    (hg : Term Γ g) (hk : Term Γ k) (hn : Term Γ n) (hA : Term Γ A)
    (hB : Term Γ B) (ht : Term Γ t) (hu : Term Γ u) (ha : Term Γ a)
    (hb : Term Γ b) (hf : Term Γ f)
    : Def T Γ (fun z => P.PoolBranch (g z) (k z) (n z) (A z) (B z) (t z) (u z) (a z) (b z) (f z)) := by
  unfold PoolBranch; kp_form

theorem check_Split (P : Params T) {g k n A B f : X → U}
    (hg : Term Γ g) (hk : Term Γ k) (hn : Term Γ n) (hA : Term Γ A)
    (hB : Term Γ B) (hf : Term Γ f)
    : Def T Γ (fun z => P.Split (g z) (k z) (n z) (A z) (B z) (f z)) := by
  unfold Split; kp_form

theorem check_Op (P : Params T) {k x g : X → U}
    (hk : Term Γ k) (hx : Term Γ x) (hg : Term Γ g)
    : Def T Γ (fun z => P.Op (k z) (x z) (g z)) := by
  unfold Op; kp_form
end GapStudy.Separation

namespace R5TranslatePool.Params
variable {U : Type} {T : Relation U} (P : Params T) {g h k x : U}

theorem past (e : ∀j, Mem T j P.H.omega → Mem T j k → ∀y, Mem T y P.c →
    (Graph.Entry T g j y ↔ Graph.Entry T h j y)) : P.Op k x g → P.Op k x h := by
  have move {j n A B f} (m : P.SubHit g k j n A B f) : P.SubHit h k j n A B f := by
    obtain ⟨u,v,b,c,y,p,a,r⟩ := m
    exact ⟨u,v,b,c,y,p,a,(e _ u v _ p).mp r⟩
  rintro ⟨n,m,A,l,B,r,f,d,o,t,v,z,u,w,j,a,b,p,c,i,q,h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩
  refine ⟨n,m,A,l,B,r,f,d,o,t,v,z,u,w,j,a,b,p,c,i,q,h₀,h₁,h₂,?_,?_,?_,?_⟩
  · intro y
    obtain ⟨s,a,b,f⟩ := h₃ y
    exact ⟨s,a,b,move f⟩
  · intro y
    obtain ⟨s,a,b,p,c,q,d,u,f,g⟩ := h₄ y
    exact ⟨s,a,b,p,c,q,d,u,move f,move g⟩
  · intro y
    obtain ⟨s,a,b,p,c,q,d,u,f,g⟩ := h₅ y
    exact ⟨s,a,b,p,c,q,d,u,f,move g⟩
  intro y
  obtain ⟨s,a,b,p,c,q,d,u,f,g⟩ := h₆ y
  exact ⟨s,a,b,p,c,q,d,u,f,move g⟩

def Solved (g : U) := ∀k, Mem T k P.H.omega → ∀x, Mem T x P.c →
  (Graph.Entry T g k x ↔ P.Op k x g)

theorem solve [Nonempty U] : ∃g, P.Solved g := by
  refine recurse P.H P.c P.Op (fun a b c => check_Op P a b c) ?_
  intro k x g h _ _ e
  exact ⟨P.past e,P.past (fun j a b y c => (e j a b y c).symm)⟩
end R5TranslatePool.Params
