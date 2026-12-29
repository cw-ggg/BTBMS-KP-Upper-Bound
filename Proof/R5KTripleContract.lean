import R5KTripleBase

/-! Conclusions of one reflection and of three reflections at the original control. -/
set_option autoImplicit false
namespace R5KTriple
open QB QB.History R5KCollapse
variable {n : ℕ} {P : Route n}

structure Reflection (w v : World P) (c : P.Name) (q : Word P.Name) (f : P.Name → P.Name) : Prop
    extends Keep w v q f where
  endpoint : v.d = c
  same : v.A = w.A
  fixed : ∀ {a}, a ∈ w.S → a < c → f a = a
  future : Future w v c f

structure Allocation (w v : World P) (c : P.Name) (q r : Word P.Name) (I : Finset (Word Unit))
    (f : P.Name → P.Name) (z x : P.Name) : Prop extends Reflection w v c q f where
  extra : I ⊆ v.I
  registered : shape r ∈ v.I
  mz : z ∈ v.S
  mx : x ∈ v.S
  late : ∀ {a}, a ∈ w.S → f a < z
  zx : z < x
  xc : x < c
  bridge : E P r z x
  reserve : E P r z v.d
  fresh : E P r x v.d
  copied : ∀ {a p}, a ∈ w.S → Known w p → Cheaper p q → E P p a w.d → E P (rename f p) (f a) x

variable {w v u : World P} {c z x : P.Name} {q r : Word P.Name} {I : Finset (Word Unit)}
  {f g : P.Name → P.Name}

theorem World.pre (w : World P) {a} (h : a ∈ w.S) : InPrefix w w.d a := ⟨h,w.below _ h⟩

theorem Known.listed (h : Known w q) : Listed w w.d q := ⟨h.1,fun a ha => w.pre (h.2 a ha)⟩

theorem Reflection.lose (a : Reflection w v c q f) {ρ : ℕ → Ordinal.{0}} {o : P.Name → Ordinal.{0}}
    (mo : Monotone o) (l : Lose ρ o w) : Lose ρ o v := by
  intro i hi
  rw [a.same] at hi
  rw [a.endpoint]; exact (mo (w.below _ a.future.at_mem).le).trans_lt (l i hi)

theorem Allocation.pay (a : Allocation w v c q r I f z x) : Pay v r := ⟨x,a.mx,a.fresh⟩

theorem Allocation.follow (a : Allocation w v c q r I f z x) (closed : Closed r)
    (h : Future v u x g) : Keep w u q (g ∘ f) ∧ Pay u r := by
  have pre {b} (hb : b ∈ w.S) : InPrefix v x (f b) :=
    ⟨a.mem (w.pre hb),(a.late hb).trans a.zx⟩
  have listed {p} (hp : Known w p) : Listed v x (rename f p) := by
    refine ⟨by rw [shape_rename]; exact a.shapes hp.1,?_⟩
    intro b hb
    obtain ⟨y,hy,rfl⟩ := rename_visible.mp hb
    exact pre (hp.2 y hy)
  have bz : InPrefix v x z := ⟨a.mz,a.zx⟩
  refine ⟨⟨⟨fun hb => h.mem (pre hb.1),fun hb hd l => h.mono (pre hb.1) (pre hd.1)
    (a.mono hb hd l),fun hb => (h.left (pre hb.1)).trans (a.left hb),a.shapes.trans h.shapes,
    a.nums.trans h.nums,?_⟩,?_⟩,g z,h.mem bz,?_⟩
  · intro b d p hb hd hp e
    rw [← rename_twice]
    exact h.inside (pre hb.1) (pre hd.1) (listed ⟨hp.1,fun y hy => (hp.2 y hy).1⟩)
      (a.inside hb hd hp e)
  · intro b p hb hp l e
    rw [← rename_twice]
    exact h.terminal (pre hb) (listed hp) (a.copied hb hp l e)
  · have k := h.terminal bz ⟨a.registered,fun b hb => (closed b hb).elim⟩ a.bridge
    rwa [closed.rename_eq] at k

end R5KTriple
