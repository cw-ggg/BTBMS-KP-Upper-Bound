import R5NewClockInternal

/-! 数码有序的门电路。真值逐赋值计算，允许任意非标准深度。
否定合取的两个输入码与量词的唯一输入码均在当前码之前。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
noncomputable section
namespace R5NewClock.Truth
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj Cut
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D} {K : Space D}
    {X : Type} {τ : Input D X} {a u z : Obj D}

structure Gates (D : Basis M) (X : Type) where
  atom : X → Obj D → Obj D → Prop
  nand : Obj D → Obj D → Obj D → Prop
  bar : Obj D → Obj D → Prop
  update : Obj D → Obj D → Obj D → Prop

namespace Gates
variable (G : Gates D X)

structure Bounded (W : Scope D) (τ : Input D X) : Prop where
  atom : ∀ ⦃Y : Type⦄ ⦃υ : Input D Y⦄ ⦃π : Y → X⦄, Subst W υ τ π →
    ∀ ⦃f g⦄, Mark W υ f → Mark W υ g → Plain W υ (fun y => G.atom (π y) (f y) (g y))
  nand : LocalRow W G.nand
  bar : LocalRelation W G.bar
  update : LocalRow W G.update

def step (a : Obj D) (x : X) (P : Obj D → Obj D → Prop) (i z : Obj D) :=
  G.atom x i z ∨
  (∃ j, mem j i ∧ ∃ k, mem k i ∧ G.nand i j k ∧ ¬(P j z ∧ P k z)) ∨
  ∃ j, mem j i ∧ G.bar i j ∧ ¬∃ w, mem w a ∧ G.update i z w ∧ P j w

def body (a : Obj D) (x : X) (g : Obj D) := G.step a x (bit g)

theorem rule (l : W.has a) (d : G.Bounded W τ) : Rule W τ (G.body a) := by
  constructor
  · intro Y υ π m g i z p q r
    refine (d.atom m q r).or (Plain.or (Plain.existsPart false q ?_) (Plain.existsPart false q ?_))
    · intro Z κ σ n j t
      refine Plain.existsPart false (n.pull q) ?_
      intro L ξ γ v k h
      let e := n.trans v
      exact (d.nand (e.pull q) (v.pull t) h).and
        ((bit_plain (e.pull p) (v.pull t) (e.pull r)).and
          (bit_plain (e.pull p) h (e.pull r))).neg
    intro Z κ σ n j t
    refine (d.bar (n.pull q) t).and (Plain.neg (Plain.existsPart false (Mark.const l) ?_))
    intro L ξ γ v w h
    let e := n.trans v
    exact (d.update (e.pull q) (e.pull r) h).and (bit_plain (e.pull p) (v.pull t) h)
  intro x i g h m r
  have j (k z : Obj D) (q : mem k i) : bit g k z ↔ bit h k z := by
    have t := r k ((ordinal_ord _).1 _ m _ q) q
    constructor
    · rintro ⟨y,_,b,c⟩
      have w := (t _).mp b
      exact ⟨y,w.bounds.2,w,c⟩
    rintro ⟨y,_,b,c⟩
    have w := (t _).mpr b
    exact ⟨y,w.bounds.2,w,c⟩
  funext z
  apply propext
  refine or_congr Iff.rfl (or_congr (exists_congr fun k => and_congr_right fun b =>
    exists_congr fun l => and_congr_right fun c => ?_) (exists_congr fun k =>
      and_congr_right fun b => ?_))
  · exact and_congr Iff.rfl (not_congr (and_congr (j k z b) (j l z c)))
  exact and_congr Iff.rfl (not_congr (exists_congr fun w => and_congr Iff.rfl
    (and_congr Iff.rfl (j k w b))))

def sat (W : Scope D) (a : Obj D) := Value W a (G.body a)

theorem unfold_sat (s : Schemas W 1) (n : Numerical W) (l : W.has a) (d : G.Bounded W τ)
    {x : X} (q : Active W τ x) {i : Obj D} (m : Here i) (r : mem z a) :
    G.sat W a x i z ↔ G.step a x (G.sat W a x) i z := by
  have b := G.rule l d
  obtain ⟨g,v,p,e⟩ := truth s n l b q
  have k : G.sat W a x = bit g := funext fun i => funext fun z =>
    propext (exact_value n l b q v p i z)
  exact (e i z m r).trans (by rw [k]; exact Iff.rfl)

/-- 同一张表同时给所有内部码上的原子、否定合取和量词方程。 -/
theorem simultaneous (s : Schemas W 1) (n : Numerical W) (l : W.has a)
    (d : G.Bounded W τ) {x : X} (q : Active W τ x) :
    ∃ g, W.has g ∧ (∀ i z, bit g i z ↔ G.sat W a x i z) ∧
      ∀ i z, Here i → mem z a → (bit g i z ↔ G.step a x (bit g) i z) := by
  have b := G.rule l d
  obtain ⟨g,v,p,e⟩ := truth s n l b q
  have k := fun i z => (exact_value n l b q v p i z).symm
  exact ⟨g,v,k,fun i z m r => (k i z).trans (e i z m r)⟩

end Gates

/-- 量词压栈可直接用任意有界的取值域，赋值域取上文的所有内部有限列。 -/
def pushes (P : Obj D → Obj D → Prop) (b i z w : Obj D) :=
  ∃ v, mem v b ∧ P i v ∧ w = pair v z

theorem pushes_plain {P : Obj D → Obj D → Prop} (q : LocalRelation W P) (v : W.has a) :
    LocalRow W (pushes P a) := by
  intro X τ f g h p t r
  refine Plain.existsPart false (Mark.const v) ?_
  intro Y υ π m y l
  exact (q (m.pull p) l).and (Plain.pair (m.pull r) l (m.pull t))

theorem pushes_iff {P : Obj D → Obj D → Prop} {f : Obj D → Obj D} (s : Stacks W a u f)
    (l : mem z u) (i : Obj D) (Q : Obj D → Prop) :
    (∃ w, mem w u ∧ pushes P a i z w ∧ Q w) ↔ ∃ v, mem v a ∧ P i v ∧ Q (pair v z) := by
  constructor
  · rintro ⟨w,_,⟨v,h,k,rfl⟩,e⟩
    exact ⟨v,h,k,e⟩
  exact fun ⟨v,h,k,e⟩ => ⟨_,s.push h l,⟨_,h,k,rfl⟩,e⟩

end R5NewClock.Truth
