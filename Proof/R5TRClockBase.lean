import R5AdmissibleDomainTheory
import ZThree.Lex

/-! Real-labelled clocks in the given Henkin model. All tests are lower. -/
set_option autoImplicit false
namespace R5TRClock
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local R5AdmissibleDomain
open OmegaY.PTO.Gap.SetTree (Term)
open OneY.PairPTO.ACA (lessIndex)
noncomputable section
variable {M : Model} {G : Ground M} {A : Axis M}

structure Paid (A : Axis M) : Prop where
  low : A.Defined
  order : Linear M A.has A.lt
  wf : InternalWF M A.has A.lt

theorem full (w : HasW G) : ∃ B : Alphabet M, B.toGround = G ∧ ∀ x, B.C x := by
  obtain ⟨E,I,h,k⟩ := w
  let B : Alphabet M := ⟨G,fun x => M.upper x I,G.edge E,
    ⟨k.2.2.2,fun {_ _} => k.2.2.1 _ _,fun a b => G.edge_def (Term.const _) a b⟩,
    fun t => Simple.elem t (Term.const _),fun _ => h _,fun _ _ => h _⟩
  exact ⟨B,rfl,h⟩

theorem Paid.materialize (G : Ground M) (h : Paid A) :
    ∃ I E, RealClock.Clock G I E ∧ (∀ x, M.upper x I ↔ A.has x) ∧
      ∀ x y, G.edge E x y ↔ A.lt x y := by
  obtain ⟨I,d⟩ := unary_family G.low h.low.has
  obtain ⟨E,e⟩ := binary_family G h.low.lt
  refine ⟨I,E,?_,d,e⟩
  simp only [RealClock.Clock,d,e]
  exact ⟨h.order.irrefl,h.order.trans,h.order.tri,h.wf⟩

def Lower (P : M.F → M.R → M.R → Prop) :=
  ∀ {X : Type} {Γ : Ctx M X} {f i x}, Term Γ.fam f → Term Γ.real i → Term Γ.real x →
    Simple Γ (fun w => P (f w) (i w) (x w))

theorem compile {P : M.F → M.R → M.R → Prop} (d : Lower (M:=M) P) :
    ∃ p : Low, ∃ ρ : Env M, ∀ H i x, p.eval (RealClock.input ρ i x H) ↔ P H i x := by
  let Γ := (null M Unit).upR.upR.upF
  have s : Simple Γ (fun u => P u.2 u.1.1.2 u.1.2) :=
    d (.inl (.inl rfl)) ((Map.upF (null M Unit).upR.upR).real
      ((Map.upR (null M Unit).upR).real (r:=Prod.snd) (.inl (.inl rfl))))
      ((Map.upF (null M Unit).upR.upR).real (r:=Prod.snd) (.inl (.inl rfl)))
  obtain ⟨p,v,a,t⟩ := Code.low_iff.mp s
  obtain ⟨f,u,b,r⟩ := bindF a
  obtain ⟨g,y,c,k⟩ := bindR b
  obtain ⟨l,z,_,m⟩ := bindR c
  refine ⟨((p.rename f).renameR g).renameR (Env.lift l),z (),fun H i x => ?_⟩
  have e : (RealClock.input (z ()) i x H).pullR (Env.lift l) =
      (((((z ()).bind .real i).pullR l).bind .real x).top H) := by
    change Env.mk _ _ _ = Env.mk _ _ _
    congr 1
    funext j; cases j <;> rfl
  rw [Low.renameR_eval,e,m,Low.renameR_eval]
  change (p.rename f).eval (((((y ((),i)).bind .real x).pullR g).top H)) ↔ _
  rw [k,Low.rename_eval,r]
  exact t ((((),i),x),H)

def Earlier (G : Ground M) (A : Axis M) (F : M.F) (i : M.R) (H : M.F) :=
  ∀ z, M.upper z H ↔ M.upper z F ∧ ∃ j, A.has j ∧ A.lt j i ∧ ∃ y, G.pair j y = z

theorem Earlier.read {F H : M.F} {i : M.R} (e : Earlier G A F i H) (j y : M.R) :
    G.edge H j y ↔ G.edge F j y ∧ A.has j ∧ A.lt j i := by
  refine (e _).trans (and_congr Iff.rfl ⟨?_,fun a => ⟨_,a.1,a.2,_,rfl⟩⟩)
  rintro ⟨_,a,b,_,k⟩
  obtain ⟨rfl,rfl⟩ := G.pair_eq k
  exact ⟨a,b⟩

def Chart (G : Ground M) (A : Axis M) (P : M.F → M.R → M.R → Prop) (F : M.F) :=
  ∀ i, A.has i → ∃ H, Earlier G A F i H ∧ ∀ x, G.edge F i x ↔ P H i x

theorem Paid.recurse (h : Paid A) (sch : RealClock.Scheme G)
    {P : M.F → M.R → M.R → Prop} (d : Lower (M:=M) P) : ∃ F, Chart G A P F := by
  obtain ⟨I,E,k,s,t⟩ := h.materialize G
  obtain ⟨p,ρ,r⟩ := compile d
  obtain ⟨F,m⟩ := sch I E k p ρ
  refine ⟨F,fun i a => ?_⟩
  obtain ⟨H,u,v⟩ := m i ((s i).mpr a)
  refine ⟨H,?_,fun x => (v x).trans (r _ _ _)⟩
  simpa only [RealClock.Restricts,Earlier,s,t] using u

def filter (A : Axis M) (P : M.R → Prop) : Axis M := ⟨fun x => A.has x ∧ P x,A.lt⟩

theorem Paid.filter (h : Paid A) (G : Ground M) {P : M.R → Prop} (p : Unary (M:=M) P) :
    Paid (R5TRClock.filter A P) := by
  refine ⟨⟨fun x => (h.low.has x).and (p x),h.low.lt⟩,
    ⟨fun x a => h.order.irrefl x a.1,fun x y z a b c => h.order.trans x y z a.1 b.1 c.1,
      fun x y a b => h.order.tri x y a.1 b.1⟩,?_⟩
  rintro F ⟨x,⟨a,b⟩,c⟩
  obtain ⟨Y,t⟩ := unary_family G.low (P:=fun y => P y ∧ M.upper y F)
    (fun u => (p u).and (Simple.elem u (Term.const _)))
  obtain ⟨y,d,e,l⟩ := h.wf Y ⟨x,a,(t _).mpr ⟨b,c⟩⟩
  exact ⟨y,⟨d,((t _).mp e).1⟩,((t _).mp e).2,fun z v m n => l z v.1 m ((t _).mpr ⟨v.2,n⟩)⟩

theorem leastNumber (G : Ground M) {P : M.N → Prop} (d : Simple (numCtx M) P)
    (e : ∃ i, P i) : ∃ i, P i ∧ ∀ j, M.pred lessIndex j i → ¬P j := by
  obtain ⟨i,a⟩ := e
  by_contra h
  exact (d.neg.toDef true 0).strong G.ar.model (zero_iff.mpr G.low)
    (fun j ih b => h ⟨j,b,ih⟩) i a

end
end R5TRClock
