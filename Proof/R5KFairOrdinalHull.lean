import R5KFairOrdinalBound
/-! A countable transitive hull, with its separation operation evaluated in ZFSet. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairOrdinal
open OneY.PairPTO.ACA.Second Function

noncomputable def raw (σ : ℕ → Z) : Formula → Prop
  | .eq i j => σ i = σ j
  | .rel _ i j => σ i ∈ σ j
  | .neg p => ¬raw σ p
  | .and p q => raw σ p ∧ raw σ q
  | .ex i p => ∃ z, raw (update σ i z) p
  | _ => False

def img (f : Z → Z) (x : Z) := ZFSet.range (fun i : x => f i.val)

theorem img_mem (f : Z → Z) (x y : Z) : y ∈ img f x ↔ ∃ i ∈ x, f i = y := by
  rw [img,ZFSet.mem_range]; exact ⟨fun ⟨i,e⟩ => ⟨_,i.property,e⟩,fun ⟨i,m,e⟩ => ⟨⟨_,m⟩,e⟩⟩

def jump (k : ℕ) := ZFSet.range (fun i => ZFSet.pair (num (i+k)) (num i))

def wrap (b : Bool) (c x : Z) : Z := {x,if b then x else c}

inductive Pattern where
  | param (i : ℕ) | base (k : ℕ) | duo (p q : Pattern)
  deriving Countable

noncomputable def draw (b : Bool) (σ : ℕ → Z) : Pattern → Stream
  | .param i => fun _ => σ i
  | .base k => fun n => digit b (n+k)
  | .duo p q => fun n => {draw b σ p n,draw b σ q n}

theorem draw_line (b : Bool) (σ : ℕ → Z) (p : Pattern) : Line b (draw b σ p) := by
  induction p with
  | param => exact .const _
  | base => exact .base _
  | duo _ _ h k => exact h.duo k

inductive Code where
  | series (b : Bool) (p : Pattern) (w : Code)
  | nat (i : ℕ) | high (i : ℕ) | top | shift (i : ℕ)
  | two (x y : Code) | join (x : Code)
  | path (b : Bool) (c x : Code) | pred (x : Code)
  | put (i : ℕ) (x env : Code) | cut (p : Formula) (x env : Code)
  deriving Countable

def putVal (z : Z) : Z × (ℕ → Z) := (z,fun _ => z)

noncomputable def read : Code → Z × (ℕ → Z)
  | .series b p w => putVal (ZFSet.range (draw b (read w).2 p))
  | .nat i => putVal (num i)
  | .high i => putVal (upper i)
  | .top => putVal large
  | .shift i => putVal (jump i)
  | .two x y => putVal {(read x).1,(read y).1}
  | .join x => putVal (ZFSet.sUnion (read x).1)
  | .path b c x => putVal (img (wrap b (read c).1) (read x).1)
  | .pred x => putVal (img (stepPair (read x).1) (read x).1)
  | .put i x env => ((read x).1,update (read env).2 i (read x).1)
  | .cut p x env => putVal (ZFSet.sep (fun z => raw (update (read env).2 0 z) p) (read x).1)

def val (x : Code) := (read x).1
def D := Set.range val

inductive Fine : Z → Prop
  | mk (x : Z) (known : x ∈ D) (thin : Slim x.toSet) (down : ∀ y ∈ x, Fine y) : Fine x

variable {x y : Z}

theorem Fine.known (h : Fine x) : x ∈ D := by cases h; assumption
theorem Fine.thin (h : Fine x) : Slim x.toSet := by cases h; assumption
theorem Fine.down (h : Fine x) (e : y ∈ x) : Fine y := by cases h; exact ‹∀ y ∈ x, Fine y› _ e

theorem nat_fine (n : ℕ) : Fine (num n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    refine .mk _ ⟨.nat n,rfl⟩ (slim_small.sub ?_) ?_
    · intro x m; obtain ⟨k,_,e⟩ := (num_mem _ _).mp m; exact (small_mem x).mpr ⟨k,e⟩
    intro x m; obtain ⟨k,l,rfl⟩ := (num_mem _ _).mp m; exact ih _ l

theorem small_down (m : x ∈ small) : Fine x := by
  obtain ⟨i,rfl⟩ := (small_mem _).mp m; exact nat_fine _

theorem high_fine (n : ℕ) : Fine (upper n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    refine .mk _ ⟨.high n,rfl⟩ (slim_large.sub ?_) ?_
    · intro x m; exact (large_mem x).mpr (((upper_mem _ _).mp m).imp_right fun ⟨k,_,e⟩ => ⟨k,e⟩)
    intro x m; rcases (upper_mem _ _).mp m with r|⟨k,l,rfl⟩
    · exact small_down r
    exact ih _ l

theorem Fine.two (a : Fine x) (b : Fine y) : Fine {x,y} := by
  obtain ⟨i,rfl⟩ := a.known; obtain ⟨j,rfl⟩ := b.known
  refine .mk _ ⟨.two i j,rfl⟩ (((Slim.single _).join (Slim.single _)).sub (fun _ m => ZFSet.mem_pair.mp m)) ?_
  intro z m; rcases ZFSet.mem_pair.mp m with rfl|rfl <;> assumption

theorem Fine.pair (a : Fine x) (b : Fine y) : Fine (ZFSet.pair x y) := by
  rw [ZFSet.pair,← show ({x,x} : Z) = {x} by ext; simp]; exact (a.two a).two (a.two b)

theorem Slim.wraps {s : Set Z} (a : Slim s) (b : Bool) (c : Z) : Slim (wrap b c '' s) := by
  cases b
  · exact a.duo c
  induction a with
  | lane l => rw [← Set.range_comp]; exact .lane (l.duo l)
  | join _ _ h k => rw [Set.image_union]; exact h.join k
  | sub _ r h => exact h.sub (Set.image_mono r)

theorem draw_fine (b : Bool) (σ : ℕ → Z) (h : ∀ i, Fine (σ i)) (p : Pattern) (n : ℕ) :
    Fine (draw b σ p n) := by
  induction p with
  | param => exact h _
  | base => cases b; exact nat_fine _; exact high_fine _
  | duo _ _ j k => exact j.two k

def Clean (z : Z × (ℕ → Z)) := Fine z.1 ∧ ∀ i, Fine (z.2 i)

theorem uniform {x : Z} (h : Fine x) : Clean (putVal x) := ⟨h,fun _ => h⟩

theorem clean (c : Code) : Clean (read c) := by
  have m : val c ∈ D := ⟨c,rfl⟩
  induction c with
  | series b p w j =>
    apply uniform
    let t := draw b (read w).2 p
    have e : val (.series b p w) = ZFSet.range t := rfl
    rw [e] at m
    refine Fine.mk _ m ((Slim.lane (draw_line b (read w).2 p)).sub fun _ h => ZFSet.mem_range.mp h) ?_
    intro y r; obtain ⟨n,rfl⟩ := (ZFSet.mem_range (f := t)).mp r
    exact draw_fine _ _ (j ⟨_,rfl⟩).2 _ _
  | nat => exact uniform (nat_fine _)
  | high => exact uniform (high_fine _)
  | top =>
    apply uniform
    refine .mk _ m slim_large ?_
    intro x h; rcases (large_mem _).mp h with r|⟨_,rfl⟩
    · exact small_down r
    exact high_fine _
  | shift i =>
    have t := (Line.base (b := false) i).pair (.base 0)
    apply uniform
    refine .mk _ m ((Slim.lane t).sub fun _ h => ZFSet.mem_range.mp h) ?_
    intro x h; obtain ⟨j,rfl⟩ := (ZFSet.mem_range (f := fun n => ZFSet.pair (num (n+i)) (num n))).mp h
    exact (nat_fine _).pair (nat_fine _)
  | two _ _ h k => exact uniform ((h ⟨_,rfl⟩).1.two (k ⟨_,rfl⟩).1)
  | join x h =>
    have h := (h ⟨_,rfl⟩).1
    apply uniform
    refine .mk _ m ((h.thin.flatten (fun _ j => (h.down j).thin)).sub fun _ e => ZFSet.mem_sUnion.mp e) ?_
    intro y j; obtain ⟨z,k,l⟩ := ZFSet.mem_sUnion.mp j; exact (h.down k).down l
  | path b w x r h =>
    have h := (h ⟨_,rfl⟩).1
    apply uniform
    refine .mk _ m ((h.thin.wraps b (val w)).sub fun _ e => (img_mem _ _ _).mp e) ?_
    intro y j; obtain ⟨z,k,rfl⟩ := (img_mem (wrap b (val w)) (val x) _).mp j
    cases b
    · exact (h.down k).two (r ⟨_,rfl⟩).1
    exact (h.down k).two (h.down k)
  | pred x h =>
    have h := (h ⟨_,rfl⟩).1
    apply uniform
    refine .mk _ m ((h.thin.steps (val x)).sub fun _ e => (img_mem _ _ _).mp e) ?_
    intro y j; obtain ⟨z,k,rfl⟩ := (img_mem (stepPair (val x)) (val x) _).mp j
    apply (h.down k).pair
    rcases prev_or (val x) z with a|e
    · exact (h.down k).down a
    rwa [e]
  | put i x w h k =>
    refine ⟨(h ⟨_,rfl⟩).1,fun j => ?_⟩
    change Fine (update (read w).2 i (val x) j)
    by_cases e : j = i
    · subst j; rw [update_self]; exact (h ⟨_,rfl⟩).1
    rw [update_of_ne e]; exact (k ⟨_,rfl⟩).2 _
  | cut p x c h _ =>
    have h := (h ⟨_,rfl⟩).1
    have sub : (val (.cut p x c)).toSet ⊆ (val x).toSet := fun _ e => (ZFSet.mem_sep (p := fun z => raw (update (read c).2 0 z) p)).mp e |>.1
    apply uniform
    exact .mk _ m (h.thin.sub sub) (fun _ e => h.down (sub e))

theorem all_fine (c : Code) : Fine (val c) := (clean c).1

theorem fine (e : x ∈ D) : Fine x := by obtain ⟨c,rfl⟩ := e; exact all_fine c

theorem env (σ : ℕ → Z) (h : ∀ i, σ i ∈ D) (n : ℕ) :
    ∃ c, ∀ i < n, (read c).2 i = σ i := by
  induction n with
  | zero => exact ⟨.top,by simp⟩
  | succ n ih =>
    obtain ⟨c,t⟩ := ih; obtain ⟨z,e⟩ := h n
    refine ⟨.put n z c,fun i l => ?_⟩
    change update (read c).2 n (val z) i = σ i
    by_cases a : i = n
    · subst i; rwa [update_self]
    rw [update_of_ne a]; exact t _ (by omega)

end R5KFairOrdinal
