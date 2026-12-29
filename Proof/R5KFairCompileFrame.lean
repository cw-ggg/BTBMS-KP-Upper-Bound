import R5KLowerRestart
import R5KLogicAssigned

/-! Closed prices on the permanent name order. The register contains all
rungs through L. It can be enlarged before installing a new token. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairCompile
open R5KLowerGap R5KLowerRestart.FairRun
abbrev D := Set.Iio b
abbrev OrderD := IsWellOrder D (· < ·)
abbrev Inc (o : OrderD) := Graph.pos o
abbrev Edge (i : ℕ) (x y : X) := graph.edge (J i) x y

structure World where
  d : D
  S : Finset X
  below : ∀ x ∈ S, x < d.val
  A : Finset ℕ
  L : ℕ

def Pay (w : World) (q : ℕ) := ∃ x ∈ w.S, Edge q x w.d.val
def Lose (o : OrderD) (ρ : Valuation) (w : World) := ∀ i ∈ w.A, Inc o w.d < ρ i
def Pre (w : World) (y a : X) := a ∈ w.S ∧ a < y
structure Place (w v : World) (y : X) (f : X → X) : Prop where
  mem : ∀ {a}, Pre w y a → f a ∈ v.S
  mono : ∀ {a b}, Pre w y a → Pre w y b → a < b → f a < f b
  left : ∀ {a}, Pre w y a → f a ≤ a
  nums : w.A ⊆ v.A
  reg : w.L ≤ v.L
  inside : ∀ {a b i}, Pre w y a → Pre w y b → i ≤ w.L → Edge i a b → Edge i (f a) (f b)
structure Future (w v : World) (x : X) (f : X → X) : Prop extends Place w v x f where
  pivot : x ∈ w.S
  short : v.d.val ≤ x
  terminal : ∀ {a i}, Pre w x a → i ≤ w.L → Edge i a x → Edge i (f a) v.d.val
structure Keep (w v : World) (q : ℕ) (f : X → X) : Prop extends Place w v w.d.val f where
  terminal : ∀ {a i}, a ∈ w.S → i ≤ w.L → i < q → Edge i a w.d.val → Edge i (f a) v.d.val

variable {w v u : World} {x y z : X} {q r i : ℕ} {f g : X → X} {o : OrderD} {ρ : Valuation}

theorem lower (e : Edge q x y) (h : i ≤ q) : Edge i x y :=
  R5KLowerRestart.Route.weaken e (R5KLowerRestart.Price.rung_fits i 0)
    (between i).1 (prices.monotone h)

theorem Pay.lower (p : Pay w q) (h : i ≤ q) : Pay w i := by
  obtain ⟨a,m,e⟩ := p
  exact ⟨a,m,R5KFairCompile.lower e h⟩

theorem Lose.down (l : Lose o ρ w) (m : v.d ≤ w.d) (h : v.A = w.A) : Lose o ρ v := by
  letI := o
  have inc : StrictMono (Inc o) := fun _ _ e => (Ordinal.typein_lt_typein _).mpr e
  exact fun i e => (inc.monotone m).trans_lt (l i (h ▸ e))

theorem whole (m : x ∈ w.S) : Pre w w.d.val x := ⟨m,w.below _ m⟩
theorem earlier (k : Pre w y x) (j : Pre w x z) : Pre w y z := ⟨j.1,j.2.trans k.2⟩
theorem subplace (p : Place w v y f) (k : Pre w y x) (j : Pre w x z) : Pre v (f x) (f z) :=
  ⟨p.mem (earlier k j),p.mono (earlier k j) k j.2⟩

theorem Future.lt (h : Future w v x f) : v.d < w.d := h.short.trans_lt (w.below _ h.pivot)

theorem compose (p : Place w v y f) (k : Pre w y x) (h : Future v u (f x) g) :
    Future w u x (g ∘ f) where
  mem j := h.mem (subplace p k j)
  mono j l m := h.mono (subplace p k j) (subplace p k l) (p.mono (earlier k j) (earlier k l) m)
  left j := (h.left (subplace p k j)).trans (p.left (earlier k j))
  nums := p.nums.trans h.nums
  reg := p.reg.trans h.reg
  inside j l m e := h.inside (subplace p k j) (subplace p k l) (m.trans p.reg)
    (p.inside (earlier k j) (earlier k l) m e)
  pivot := k.1
  short := h.short.trans (p.left k)
  terminal j m e := h.terminal (subplace p k j) (m.trans p.reg) (p.inside (earlier k j) k m e)

theorem reflect (m : x ∈ w.S) (e : Edge q x w.d.val) (extra : ℕ) :
    ∃ v f, Keep w v q f ∧ Future w v x f ∧ v.d.val = x ∧ v.A = w.A ∧ extra ≤ v.L := by
  obtain ⟨f,a,b',k,i,t⟩ := batches e (between q).1 (w.below _ m) w.S m w.below
    (Finset.range (w.L+1))
  let v : World := ⟨⟨x,(w.below _ m).trans w.d.property⟩,w.S.image f,by
    intro y h; obtain ⟨z,j,rfl⟩ := Finset.mem_image.mp h; exact b' _ j,w.A,max w.L extra⟩
  have p : Place w v w.d.val f := {
    mem := fun h => Finset.mem_image_of_mem f h.1
    mono := fun h j l => a h.1 j.1 l
    left := fun {y} h => by
      rcases lt_or_ge y x with lt|le
      · exact (k _ h.1 lt).le
      exact (b' _ h.1).le.trans le
    nums := Finset.Subset.refl _
    reg := le_max_left ..
    inside := fun h j l => i _ h.1 _ j.1 _ (Finset.mem_range.mpr (Nat.lt_succ_of_le l)) }
  refine ⟨v,f,⟨p,fun h j l => t _ h _ (Finset.mem_range.mpr (Nat.lt_succ_of_le j))
    (prices l)⟩,?_,rfl,rfl,le_max_right ..⟩
  exact ⟨⟨fun h => p.mem (whole h.1),fun h j => p.mono (whole h.1) (whole j.1),
    fun h => p.left (whole h.1),p.nums,p.reg,fun h j => p.inside (whole h.1) (whole j.1)⟩,
    m,le_rfl,fun h _ a => by change Edge _ _ x; rw [k _ h.1 h.2]; exact a⟩

structure Fresh (w v : World) (q r : ℕ) (f : X → X) (x : X) : Prop extends Keep w v q f where
  late : ∀ {a}, a ∈ w.S → f a < x
  memx : x ∈ v.S
  edge : Edge r x v.d.val
  paid : Pay v r
  same : v.A = w.A
  lt : v.d < w.d
  registered : r ≤ v.L
  follow : ∀ {u g}, Future v u x g → Keep w u q (g ∘ f) ∧ Pay u r

theorem restrict {c : X} (m : c ∈ w.S) (p : Keep w v q f) (short : v.d.val ≤ c)
    (edge : ∀ {y i}, Pre w c y → i ≤ w.L → Edge i y c → Edge i (f y) v.d.val) :
    Future w v c f :=
  ⟨⟨fun h => p.mem (whole h.1),fun h j => p.mono (whole h.1) (whole j.1),
    fun h => p.left (whole h.1),p.nums,p.reg,fun h j => p.inside (whole h.1) (whole j.1)⟩,
    m,short,edge⟩

theorem freshAt {c : X} (m : c ∈ w.S) (e : Edge q c w.d.val) (lt : r < q) :
    ∃ v f x, Fresh w v q r f x ∧ Future w v c f ∧
      ∀ {u g}, Future v u x g → Future w u c (g ∘ f) := by
  obtain ⟨t,f,p,old,ec,a,l⟩ := reflect m e r
  obtain ⟨z,x,zx,xc,zxe,zce,xce,late,copy⟩ := Graph.allocate batches e (w.below _ m)
    (prices lt) (lower e lt.le) t.S (by rw [← ec]; exact t.below) (Finset.range (t.L+1))
  let v : World := ⟨t.d,insert x (insert z t.S),by
    intro y hy
    rw [ec]; rcases Finset.mem_insert.mp hy with rfl|j
    · exact xc
    rcases Finset.mem_insert.mp j with rfl|h
    · exact zx.trans xc
    exact (late _ h).trans (zx.trans xc),t.A,t.L⟩
  have ins : t.S ⊆ v.S := fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  have k : Keep w v q f := ⟨⟨fun h => ins (p.mem h),p.mono,p.left,p.nums,p.reg,p.inside⟩,p.terminal⟩
  have al {y} (h : y ∈ w.S) : f y < x := (late _ (p.mem (whole h))).trans zx
  have before {y} (h : y ∈ w.S) : Pre v x (f y) := ⟨k.mem (whole h),al h⟩
  have mz : z ∈ v.S := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
  have fr : Fresh w v q r f x := by
    refine ⟨k,al,Finset.mem_insert_self ..,?_,⟨z,mz,?_⟩,a,?_,l,?_⟩
    · change Edge r x t.d.val; rwa [ec]
    · change Edge r z t.d.val; rwa [ec]
    · change t.d.val < w.d.val; rw [ec]; exact w.below _ m
    intro u g h
    refine ⟨⟨⟨fun j => h.mem (before j.1),fun j i => fun lt' => h.mono (before j.1)
      (before i.1) (k.mono j i lt'),fun j => (h.left (before j.1)).trans (k.left j),
      k.nums.trans h.nums,k.reg.trans h.reg,fun j i y e' => h.inside (before j.1)
      (before i.1) (y.trans k.reg) (k.inside j i y e')⟩,?_⟩,
      g z,h.mem ⟨mz,zx⟩,h.terminal ⟨mz,zx⟩ l zxe⟩
    intro y i hy low small e'
    apply h.terminal (before hy) (low.trans k.reg)
    apply copy _ (p.mem (whole hy)) _ (Finset.mem_range.mpr (Nat.lt_succ_of_le (low.trans p.reg)))
    rw [← ec]; exact p.terminal hy low small e'
  refine ⟨v,f,x,fr,restrict m k ec.le old.terminal,?_⟩
  intro u g h
  refine restrict m (fr.follow h).1 (h.short.trans xc.le) ?_
  intro y i hy low ed
  apply h.terminal (before hy.1) (low.trans k.reg)
  apply copy _ (p.mem (whole hy.1)) _ (Finset.mem_range.mpr (Nat.lt_succ_of_le (low.trans p.reg)))
  rw [← ec]; exact old.terminal hy low ed

theorem fresh (pay : Pay w q) (lt : r < q) : ∃ v f x, Fresh w v q r f x := by
  obtain ⟨_,m,e⟩ := pay
  obtain ⟨v,f,x,k,_⟩ := freshAt m e lt
  exact ⟨v,f,x,k⟩

def add (w : World) (i : ℕ) := { w with A := insert i w.A }
theorem addKeep (w : World) (i q : ℕ) : Keep w (add w i) q id :=
  ⟨⟨fun h => h.1,fun _ _ l => l,fun _ => le_rfl,Finset.subset_insert ..,le_rfl,
    fun _ _ _ e => e⟩,fun _ _ _ e => e⟩
end R5KFairCompile
