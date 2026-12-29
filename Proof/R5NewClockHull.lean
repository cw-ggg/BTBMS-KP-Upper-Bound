import R5NewClockCapture

/-! 一个集合同时保留全域时钟、指定种子、两类截面和所有参数的递归表。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
noncomputable section
namespace R5NewClock.Cut
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D} {K : Space D}
    {X Y : Type} {τ : Input D X} {υ : Input D Y} {π : Y → X}
    {f g : Y → Obj D} {t a : Obj D}
    (A : Frame W) (B : Ground A.view)

def Test (W : Scope D) (τ : Input D X) (P : X → Obj D → Prop) :=
  ∀ ⦃Y : Type⦄ ⦃υ : Input D Y⦄ ⦃π : Y → X⦄, Subst W υ τ π →
    ∀ ⦃f⦄, Mark W υ f → ∀ b, Grade W b 1 υ (fun y => P (π y) (f y))

def Outputs (τ : Input D X) (P : X → Obj D → Prop) (a t : Obj D) :=
  ∀ x, WithinSet t τ x → ∃ u, mem u t ∧ Sub u a ∧ ∀ y, mem y a → (mem y u ↔ P x y)

theorem outputs {P : X → Obj D → Prop} (s : Prepared W 1 K) (k : Packs τ)
    (p : Test W τ P) (l : W.has a) : Require W K 1 (Outputs τ P a) := by
  let F := fun x u => Sub u a ∧ ∀ y, mem y a → (mem y u ↔ P x y)
  have d : Grade W false 1 (extra τ) (fun w => F w.1 w.2) := by
    have r := s.schemas.rules 1 le_rfl
    refine r.both ((Frame.sub_plain (Mark.snd W τ) (Mark.const l)).grade _ _)
      (r.forallPart false (Mark.const l) ?_)
    intro Y υ π m y h
    exact iff_grade s.schemas (Plain.mem h (m.pull (Mark.snd W τ)))
      (p ((Subst.fst W τ).trans m) h)
  refine (k.existential (P:=F) s d).weaken ?_
  intro t h e x u
  have v := p (Subst.constant (u.active h.has) (OneArg D)) (Mark.id W) false
  obtain ⟨b,j,q⟩ := (s.schemas.rules 1 le_rfl).sep v l
  exact e x u ⟨b,j,fun _ z => ((q _).mp z).1,fun _ z => (q _).trans (and_iff_right z)⟩

structure Hull (K : Space D) (a t : Obj D) : Prop where
  rich : Rich W K t
  transitive : Trans t
  seed : Sub a t
  base : A.HoldsBase t
  absolute : ∀ I E, Clock A B t I E ↔ A.region t I ∧ A.region t E ∧ RealClock.Clock B I E
  designated : ∃ E I, (∀ x, A.view.upper x I) ∧ Clock A B t I E

theorem realize {P : Obj D → Prop} (s : Prepared W 1 K) (l : W.has a)
    (p : Require W K 1 P) : ∃ t, Hull A B K a t ∧ P t := by
  obtain ⟨E,I,h,q⟩ := hasW A B
  have req := ((transitive_requirement s).and s.toWorking (detect A B s)).and s.toWorking p
  have v := Scope.adj (Scope.adj (Scope.adj l E.property.1) I.property.1) A.has_base
  obtain ⟨t,g,u,⟨tr,r⟩,z⟩ := req.realize s v
  have step {x y : Obj D} (j : Sub (adj x y) t) : Sub x t ∧ mem y t :=
    ⟨fun _ b => j _ ((mem_adj _ _ _).mpr (.inl b)),j _ ((mem_adj _ _ _).mpr (.inr rfl))⟩
  obtain ⟨u,b⟩ := step u
  obtain ⟨u,i⟩ := step u
  obtain ⟨u,e⟩ := step u
  have d := fun I E => reflect_clock A B (I:=I) (E:=E) g.has r
  exact ⟨t,⟨g,tr,u,A.holds_base (tr _ b),d,E,I,h,(d I E).mpr ⟨i,e,q⟩⟩,z⟩

theorem uniform_hull {T : X → Obj D → Obj D → Obj D → Prop}
    {P : Y → Obj D → Prop} (s : Prepared W 1 K) (l : W.has a)
    (k : Packs τ) (d : Uniform W τ T) (j : Packs υ) (p : Test W υ P) :
    ∃ t, Hull A B K a t ∧ Outputs υ P (omegaObj D) t ∧ Outputs υ P A.set t ∧ Solves A B τ T t := by
  have m := outputs s j p A.nums.omega
  have n := outputs s j p A.power.1
  exact realize A B s l (m.and s.toWorking (n.and s.toWorking
    ((solves A B s k d).weaken fun _ _ h => h.2.2)))

end R5NewClock.Cut
