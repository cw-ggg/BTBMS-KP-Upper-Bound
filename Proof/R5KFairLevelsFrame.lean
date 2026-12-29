import R5KFairCompile

/-! Finite registration of actual closed keys, including keys outside the J sequence.
Adapted from FairRun.batches and FairCompile.Frame. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairLevels
open R5KLowerGap R5KLowerRestart.FairRun BTBMS
open R5KLowerRestart (Route Price)
open R5KFairCompile (D OrderD Inc Edge bank)

abbrev Paid (q : Key) (x y : X) := graph.edge q x y

theorem table {u v : X} {q : Key} (e : Paid q u v) (S : Finset X)
    (l : ∀ x ∈ S, x < v) (I : Finset Key) :
    ∃ f : X → X, StrictMonoOn f S ∧ (∀ x ∈ S, f x < u) ∧ (∀ x ∈ S, x < u → f x = x) ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ i ∈ I, Paid i x y → Paid i (f x) (f y)) ∧
      (∀ x ∈ S, ∀ i ∈ I, i < q → Paid i x v → Paid i (f x) u) := by
  classical
  let cl (i : Key) : Route.Cost X := fun _ => i
  let A := ((S ×ˢ S ×ˢ I).filter fun k => Paid (k.2.2) k.1 k.2.1).toList
  let B := ((S ×ˢ I).filter fun k => k.2 < q ∧ Paid (k.2) k.1 v).toList
  let left := fun k : X × X × Key => (k.1,k.2.1,cl k.2.2)
  let last := fun k : X × Key => (k.1,cl k.2)
  have iok : ∀ t ∈ A.map left, route.Edge t.1 t.2.1 t.2.2 ∧ t.2.1 < v := by
    intro t ht
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
    simp only [A,Finset.mem_toList,Finset.mem_filter,Finset.mem_product] at hk
    exact ⟨hk.2,l _ hk.1.2.1⟩
  have eok : ∀ t ∈ B.map last, route.Edge t.1 v t.2 ∧ route.Cheaper t.2 (fun _ => q) := by
    intro t ht
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
    simp only [B,Finset.mem_toList,Finset.mem_filter,Finset.mem_product] at hk
    exact ⟨hk.2.2,0,fun _ _ => hk.2.1⟩
  obtain ⟨f,d⟩ := Route.batch fair (c := u) (u := v) (β := fun _ => q) e S.toList
    (by simpa using l) _ iok _ eok
  refine ⟨f,fun _ hx _ hy => d.mono _ (Finset.mem_toList.mpr hx) _ (Finset.mem_toList.mpr hy),
    by simpa using d.below,by simpa using d.fixed,?_,?_⟩
  · intro x hx y hy i hi h
    exact d.edges (left (x,y,i)) (List.mem_map.mpr ⟨(x,y,i),by simp [A,hx,hy,hi,h],rfl⟩)
  · intro x hx i hi lo h
    exact d.terminal (last (x,i)) (List.mem_map.mpr ⟨(x,i),by simp [B,hx,hi,lo,h],rfl⟩)

variable {u v : X} {q : Key}

theorem place (e : Paid q u v) (uv : u < v)
    {i : Key} (cheap : i < q) (pay : Paid (i) u v)
    (S : Finset X) (l : ∀ x ∈ S, x < u) (I : Finset Key) :
    ∃ z, z < u ∧ Paid (i) z u ∧ (∀ x ∈ S, x < z) ∧
      ∀ x ∈ S, ∀ j ∈ I, Paid (j) x u → Paid (j) x z := by
  obtain ⟨f,m,t,a,h,k⟩ := table e (insert u S) (by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|r
      · exact uv
      exact (l _ r).trans uv) (insert i I)
  have um := Finset.mem_insert_self u S
  refine ⟨_,t _ um,k _ um _ (Finset.mem_insert_self ..) cheap pay,?_,?_⟩
  · intro x hx
    have z : x ∈ insert u S := Finset.mem_insert_of_mem hx
    exact (a _ z (l _ hx)).symm.trans_lt (m z um (l _ hx))
  intro x hx j hj r
  have z : x ∈ insert u S := Finset.mem_insert_of_mem hx
  simpa only [a _ z (l _ hx)] using h x z _ um j (Finset.mem_insert_of_mem hj) r

theorem allocate (e : Paid q u v) (uv : u < v)
    {i : Key} (cheap : i < q) (pay : Paid (i) u v)
    (S : Finset X) (l : ∀ x ∈ S, x < u) (I : Finset Key) :
    ∃ z x, z < x ∧ x < u ∧ Paid (i) z x ∧ Paid (i) z u ∧ Paid (i) x u ∧
      (∀ a ∈ S, a < z) ∧ ∀ a ∈ S, ∀ j ∈ I, Paid (j) a u → Paid (j) a x := by
  obtain ⟨z,zu,h,m,_⟩ := place e uv cheap pay S l I
  obtain ⟨x,xu,k,n,t⟩ := place e uv cheap pay (insert z S) (by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|w
    · exact zu
    exact l _ w) (insert i I)
  have hz := Finset.mem_insert_self z S
  exact ⟨z,x,n _ hz,xu,t _ hz _ (Finset.mem_insert_self ..) h,h,k,m,
    fun a ha j hj => t a (Finset.mem_insert_of_mem ha) j (Finset.mem_insert_of_mem hj)⟩

end R5KFairLevels

namespace R5KFairLevels
open R5KLowerGap R5KLowerRestart.FairRun BTBMS
open R5KFairCompile (D OrderD Inc Edge bank lower)

def fees (n : ℕ) := (Finset.range (n+1)).image J
theorem fee_mem {i n : ℕ} (l : i ≤ n) : J i ∈ fees n :=
  Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le l),rfl⟩

structure World where
  d : D
  S : Finset X
  below : ∀ x ∈ S, x < d.val
  A : Finset ℕ
  L : Finset Key

def Pay (w : World) (q : ℕ) := ∃ x ∈ w.S, Edge q x w.d.val
def Lose (o : OrderD) (ρ : Valuation) (w : World) := ∀ i ∈ w.A, Inc o w.d < ρ i
def Pre (w : World) (y a : X) := a ∈ w.S ∧ a < y
structure Place (w v : World) (y : X) (f : X → X) : Prop where
  mem : ∀ {a}, Pre w y a → f a ∈ v.S
  mono : ∀ {a b}, Pre w y a → Pre w y b → a < b → f a < f b
  left : ∀ {a}, Pre w y a → f a ≤ a
  nums : w.A ⊆ v.A
  reg : w.L ⊆ v.L
  inside : ∀ {a b i}, Pre w y a → Pre w y b → i ∈ w.L → Paid i a b → Paid i (f a) (f b)
structure Future (w v : World) (x : X) (f : X → X) : Prop extends Place w v x f where
  pivot : x ∈ w.S
  short : v.d.val ≤ x
  terminal : ∀ {a i}, Pre w x a → i ∈ w.L → Paid i a x → Paid i (f a) v.d.val
structure Keep (w v : World) (q : ℕ) (f : X → X) : Prop extends Place w v w.d.val f where
  terminal : ∀ {a i}, a ∈ w.S → i ∈ w.L → i < J q → Paid i a w.d.val → Paid i (f a) v.d.val

variable {w v u : World} {x y z : X} {q r i : ℕ} {f g : X → X} {o : OrderD} {ρ : Valuation}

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
  inside j l m e := h.inside (subplace p k j) (subplace p k l) (p.reg m)
    (p.inside (earlier k j) (earlier k l) m e)
  pivot := k.1
  short := h.short.trans (p.left k)
  terminal j m e := h.terminal (subplace p k j) (p.reg m) (p.inside (earlier k j) k m e)

theorem reflect {key : Key} (m : x ∈ w.S) (e : Paid key x w.d.val) (cost : J q ≤ key) (extra : Finset Key) :
    ∃ v f, Keep w v q f ∧ Future w v x f ∧ v.d.val = x ∧ v.A = w.A ∧ extra ⊆ v.L := by
  obtain ⟨f,a,b',k,i,t⟩ := table e w.S w.below w.L
  let v : World := ⟨⟨x,(w.below _ m).trans w.d.property⟩,w.S.image f,by
    intro y h; obtain ⟨z,j,rfl⟩ := Finset.mem_image.mp h; exact b' _ j,w.A,w.L ∪ extra⟩
  have p : Place w v w.d.val f := {
    mem := fun h => Finset.mem_image_of_mem f h.1
    mono := fun h j l => a h.1 j.1 l
    left := fun {y} h => by
      rcases lt_or_ge y x with lt|le
      · exact (k _ h.1 lt).le
      exact (b' _ h.1).le.trans le
    nums := Finset.Subset.refl _
    reg := Finset.subset_union_left
    inside := fun h j l => i _ h.1 _ j.1 _ l }
  refine ⟨v,f,⟨p,fun h j l => t _ h _ j (l.trans_le cost)⟩,?_,rfl,rfl,Finset.subset_union_right⟩
  exact ⟨⟨fun h => p.mem (whole h.1),fun h j => p.mono (whole h.1) (whole j.1),
    fun h => p.left (whole h.1),p.nums,p.reg,fun h j => p.inside (whole h.1) (whole j.1)⟩,
    m,le_rfl,fun h _ a => by change Paid _ _ x; rw [k _ h.1 h.2]; exact a⟩

structure Fresh (w v : World) (q r : ℕ) (f : X → X) (x : X) : Prop extends Keep w v q f where
  late : ∀ {a}, a ∈ w.S → f a < x
  memx : x ∈ v.S
  edge : Edge r x v.d.val
  paid : Pay v r
  same : v.A = w.A
  lt : v.d < w.d
  registered : ∀ i ≤ r, J i ∈ v.L
  follow : ∀ {u g}, Future v u x g → Keep w u q (g ∘ f) ∧ Pay u r

theorem restrict {c : X} (m : c ∈ w.S) (p : Keep w v q f) (short : v.d.val ≤ c)
    (edge : ∀ {y i}, Pre w c y → i ∈ w.L → Paid i y c → Paid i (f y) v.d.val) :
    Future w v c f :=
  ⟨⟨fun h => p.mem (whole h.1),fun h j => p.mono (whole h.1) (whole j.1),
    fun h => p.left (whole h.1),p.nums,p.reg,fun h j => p.inside (whole h.1) (whole j.1)⟩,
    m,short,edge⟩

theorem freshAt {c : X} (m : c ∈ w.S) (e : Edge q c w.d.val) (lt : r < q) :
    ∃ v f x, Fresh w v q r f x ∧ Future w v c f ∧
      ∀ {u g}, Future v u x g → Future w u c (g ∘ f) := by
  obtain ⟨t,f,p,old,ec,a,l⟩ := reflect (q := q) m e le_rfl (fees r)
  obtain ⟨z,x,zx,xc,zxe,zce,xce,late,copy⟩ := allocate e (w.below _ m)
    (prices lt) (lower e lt.le) t.S (by rw [← ec]; exact t.below) t.L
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
    refine ⟨k,al,Finset.mem_insert_self ..,?_,⟨z,mz,?_⟩,a,?_,fun _ hi => l (fee_mem hi),?_⟩
    · change Edge r x t.d.val; rwa [ec]
    · change Edge r z t.d.val; rwa [ec]
    · change t.d.val < w.d.val; rw [ec]; exact w.below _ m
    intro u g h
    refine ⟨⟨⟨fun j => h.mem (before j.1),fun j i => fun lt' => h.mono (before j.1)
      (before i.1) (k.mono j i lt'),fun j => (h.left (before j.1)).trans (k.left j),
      k.nums.trans h.nums,Finset.Subset.trans k.reg h.reg,fun j i y e' => h.inside (before j.1)
      (before i.1) (k.reg y) (k.inside j i y e')⟩,?_⟩,
      g z,h.mem ⟨mz,zx⟩,h.terminal ⟨mz,zx⟩ (l (fee_mem le_rfl)) zxe⟩
    intro y i hy low small e'
    apply h.terminal (before hy) (k.reg low)
    apply copy _ (p.mem (whole hy)) _ (p.reg low)
    rw [← ec]; exact p.terminal hy low small e'
  refine ⟨v,f,x,fr,restrict m k ec.le old.terminal,?_⟩
  intro u g h
  refine restrict m (fr.follow h).1 (h.short.trans xc.le) ?_
  intro y i hy low ed
  apply h.terminal (before hy.1) (k.reg low)
  apply copy _ (p.mem (whole hy.1)) _ (p.reg low)
  rw [← ec]; exact old.terminal hy low ed

theorem fresh (pay : Pay w q) (lt : r < q) : ∃ v f x, Fresh w v q r f x := by
  obtain ⟨_,m,e⟩ := pay
  obtain ⟨v,f,x,k,_⟩ := freshAt m e lt
  exact ⟨v,f,x,k⟩

def add (w : World) (i : ℕ) := { w with A := insert i w.A }
theorem addKeep (w : World) (i q : ℕ) : Keep w (add w i) q id :=
  ⟨⟨fun h => h.1,fun _ _ l => l,fun _ => le_rfl,Finset.subset_insert ..,Finset.Subset.refl _,
    fun _ _ _ e => e⟩,fun _ _ _ e => e⟩
end R5KFairLevels
