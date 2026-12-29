import R5NewClockStacks

/-! 对任意内部行号和任意底集合的赋值列域，按数码从小到大同时求真值。
行语义只许读严格较早的行。参数在全体行上不变。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
noncomputable section
namespace R5NewClock.Truth
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {X Y : Type} {τ : Input D X} {υ : Input D Y} {π : Y → X}
    {a : Obj D} {x : X} {f g h : Y → Obj D}

abbrev Body (D : Basis M) (X : Type) := X → Obj D → Obj D → Obj D → Prop

structure Rule (W : Scope D) (τ : Input D X) (T : Body D X) : Prop where
  test : ∀ ⦃Y : Type⦄ ⦃υ : Input D Y⦄ ⦃π : Y → X⦄, Subst W υ τ π →
    ∀ ⦃f g h⦄, Mark W υ f → Mark W υ g → Mark W υ h →
      Plain W υ (fun y => T (π y) (f y) (g y) (h y))
  previous : ∀ x i g h, Here i → Align (omegaObj D) mem i g h → T x g i = T x h i

variable {T : Body D X}

def Section (a : Obj D) (T : Body D X) (x : X) (g i y : Obj D) :=
  Sub y a ∧ ∀ z, mem z a → (mem z y ↔ T x g i z)

theorem section_plain (l : W.has a) (d : Rule W τ T) (m : Subst W υ τ π)
    (u : Mark W υ f) (v : Mark W υ g) (w : Mark W υ h) :
    Plain W υ (fun y => Section a T (π y) (f y) (g y) (h y)) := by
  refine (sub_plain w (Mark.const l)).and (Plain.forallPart false (Mark.const l) ?_)
  intro Z κ σ n z k
  exact (Plain.mem k (n.pull w)).iff (d.test (m.trans n) (n.pull u) (n.pull v) k)

theorem equations (n : Numerical W) (l : W.has a) (d : Rule W τ T) (b : Active W τ x) :
    Equations W (omegaObj D) mem (Section a T x) := by
  refine ⟨n.omega,fun _ _ _ _ u v => Plain.mem u v,well_mem n.omega,?_,?_,?_,?_⟩
  · intro Y υ f g h u v w
    exact (section_plain l d (Subst.constant b υ) u v w).grade _ _
  · intro g h i y _ _ m _ k
    unfold Section
    rw [d.previous x i g h m k]
  · rintro g i y z _ _ _ _ ⟨p,u⟩ ⟨q,v⟩
    exact extensional fun w => ⟨fun t => (v w (p _ t)).mpr ((u w (p _ t)).mp t),
      fun t => (u w (q _ t)).mpr ((v w (q _ t)).mp t)⟩
  intro g i u _ m _
  have p := d.test (Subst.constant b (OneArg D)) (Mark.const u)
    (Mark.const (Scope.down n.omega m)) (Mark.id W)
  obtain ⟨y,h,k⟩ := p.fast.sep l
  exact ⟨y,h,fun _ w => ((k _).mp w).1,fun _ w => (k _).trans (and_iff_right w)⟩

abbrev Sheet (a : Obj D) (T : Body D X) (x : X) :=
  Complete (omegaObj D) mem (Section a T x)

theorem sheet_plain (n : Numerical W) (l : W.has a) (d : Rule W τ T)
    (m : Subst W υ τ π) (u : Mark W υ f) :
    Plain W υ (fun y => Sheet a T (π y) (f y)) := by
  refine Plain.and (Plain.forallPart true u ?_) (Plain.forallPart false (Mark.const n.omega) ?_)
  · intro Z κ σ r i k
    refine Plain.forallPart true (r.pull u) ?_
    intro L ξ γ v y h
    let t := r.trans v
    have g := t.pull u
    have j := v.pull k
    refine (Plain.entry g j h).imp ((Plain.mem j (Mark.const n.omega)).and
      (Plain.and (Plain.forallPart false (Mark.const n.omega) ?_)
        (section_plain l d (m.trans t) g j h)))
    intro P η δ e z w
    exact (Plain.mem w (e.pull j)).imp (row_plain (e.pull g) w)
  intro Z κ σ r i k
  exact row_plain (r.pull u) k

def Value (W : Scope D) (a : Obj D) (T : Body D X) (x : X) (i z : Obj D) :=
  ∃ g, W.has g ∧ Sheet a T x g ∧ bit g i z

theorem exact_value (n : Numerical W) (l : W.has a) (d : Rule W τ T)
    (b : Active W τ x) {g : Obj D} (u : W.has g) (p : Sheet a T x g) (i z : Obj D) :
    Value W a T x i z ↔ bit g i z := by
  refine ⟨?_,fun k => ⟨g,u,p,k⟩⟩
  rintro ⟨h,v,q,y,_,k,t⟩
  have m := (Complete.agree (equations n l d b) v u q p i y).mp k
  exact ⟨_,m.bounds.2,m,t⟩

theorem truth (s : Schemas W 1) (n : Numerical W) (l : W.has a) (d : Rule W τ T)
    (b : Active W τ x) : ∃ g, W.has g ∧ Sheet a T x g ∧ ∀ i z, Here i → mem z a →
      (Value W a T x i z ↔ T x g i z) := by
  have e := equations n l d b
  obtain ⟨g,u,p⟩ := e.solve s
  refine ⟨g,u,p,?_⟩
  intro i z m k
  rw [exact_value n l d b u p]
  constructor
  · rintro ⟨y,_,w,r⟩
    exact ((p.1.read w).2.2.2 z k).mp r
  intro r
  obtain ⟨y,v,w⟩ := p.2 i m
  exact ⟨y,v,w,((p.1.read w).2.2.2 z k).mpr r⟩

theorem delta (s : Schemas W 1) (n : Numerical W) (l : W.has a) (d : Rule W τ T)
    (m : Subst W υ τ π) (i : Mark W υ f) (z : Mark W υ h) (b : Bool) :
    Grade W b 1 υ (fun y => Value W a T (π y) (f y) (h y)) := by
  have c := sheet_plain n l d (m.trans (Subst.fst W υ)) (Mark.snd W υ)
  have v := bit_plain (Mark.snd W υ) i.fst z.fst
  cases b with
  | false =>
    exact (Rules.base W).unbound (R:=fun y g => Sheet a T (π y) g ∧ bit g (f y) (h y))
      ((c.and v).grade _ _)
  | true =>
    refine Grade.flip (P:=fun y => Value W a T (π y) (f y) (h y)) ?_
    have w := (Rules.base W).unbound (R:=fun y g => Sheet a T (π y) g ∧ ¬bit g (f y) (h y))
      ((c.and v.neg).grade _ _)
    refine w.congr ?_
    intro y p
    have j := m.active p
    constructor
    · rintro ⟨g,u,q,t⟩ r
      exact t ((exact_value n l d j u q _ _).mp r)
    intro k
    obtain ⟨g,u,q⟩ := (equations n l d j).solve s
    exact ⟨g,u,q,fun r => k ⟨g,u,q,r⟩⟩

end R5NewClock.Truth
