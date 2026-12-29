import R5KFairEnlargeGraphs
/-! Specialization of R5KFairOrdinalMove to the two-order domain. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairEnlarge
open Function R5KFairCompile R5KLogic R5KLowerGap
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KFairRegular (Columns)
open R5KFairFamilies (Ready)
open R5KLowerRestart.FairRun (X)

def R (x y : Obj) := x.2 = [] ∧ y.2 = [] ∧ Mem V x.1 y.1
def cols := Columns.fromRelation R
abbrev B := cols.B
abbrev E := cols.E
abbrev ambient := cols.ambient

variable {α : Type} {x y : Obj} {w v : World} {g : X → X} {q : ℕ}

theorem raw_wf : WellFounded R := by
  apply Subrelation.wf (r := fun a b : Obj => Mem V a.1 b.1) _ (wf.onFun (f := Prod.fst))
  exact fun h => h.2.2

theorem readback : E x y ↔ x.2 = [] ∧ y.2 = [] ∧ Mem V x.1 y.1 := by
  rw [E,cols,Columns.fromRelation_E (fun _ _ h _ => h.1)]
  exact ⟨fun h => h.2.2,fun h => ⟨raw_wf.apply _,h.2.1,h⟩⟩

theorem read_atom (a b : U) : Mem ambient (atom a) (atom b) ↔ Mem V a b :=
  readback.trans ⟨And.right ∘ And.right,fun m => ⟨rfl,rfl,m⟩⟩

theorem atom_fst (e : x.2 = []) : atom x.1 = x := Prod.ext rfl e.symm

theorem fixed (e : x.2 = []) (f : X → X) : shift f x = x := Prod.ext rfl (by simp [shift,e])

theorem stable (g : X → X) : E (shift g x) (shift g y) ↔ E x y := by
  simp only [readback,shift,List.map_eq_nil_iff]

theorem back (h : E x (shift g y)) : ∃ t, E t y ∧ shift g t = x := by
  have e := fixed (readback.mp h).1 g
  exact ⟨x,(stable g).mp (by rwa [e]),e⟩

theorem available_mem (w : World) (h : E x y) : Avail w x := by simp [Avail,(readback.mp h).1]

def out (σ : α → U) := atom ∘ σ

theorem ready (w : World) (σ : α → U) : Ready w (out σ) := by simp [Ready,out,Avail,atom]

theorem fixed_out (g : X → X) (σ : α → U) : shift g ∘ out σ = out σ := rfl

theorem movement (h : Keep w v q g) (a : Avail w y) :
    Avail v (shift g y) ∧ ∀ z, E z (shift g y) ↔ ∃ t, Avail w t ∧ E t y ∧ shift g t = z := by
  refine ⟨available h a,fun z => ⟨fun m => ?_,?_⟩⟩
  · obtain ⟨t,r,e⟩ := back m; exact ⟨t,available_mem w r,r,e⟩
  rintro ⟨t,_,r,rfl⟩; exact (stable g).mpr r

theorem extra_empty (a : X) : (0,[a]) ≠ (1,[a]) ∧ ∀ t, E t (0,[a]) ↔ E t (1,[a]) := by
  simp [readback]

abbrev TrueAt (σ : ℕ → Obj) (p : Formula) := p.Real ambient (fun _ => True) σ (fun _ _ => False)
abbrev Actual (σ : ℕ → U) (p : Formula) := TrueAt (out σ) p

theorem small_same {p : Formula} (m : Matrix true p) (σ : ℕ → U) : Actual σ p ↔ Real σ p := by
  symm
  apply Matrix.absolute m (⟨atom,fun _ _ e => congrArg Prod.fst e⟩ : U ↪ Obj) (fun _ _ => (read_atom _ _).symm)
  · intro _ z e; exact ⟨_,atom_fst (readback.mp e).1⟩
  exact fun _ => rfl

theorem good_ambient : NumberSet ambient (atom 0) ∧ Head.Ord ambient (atom 1) ∧
    ¬Index.Zero ambient (atom 1) := by
  have s := small_same Small.good.mat (seed 0 1)
  simp only [Actual,TrueAt,Real,Small.spec,out,comp_apply,seed,update_self,update_of_ne (by decide : (0:ℕ) ≠ 1)] at s
  exact s.mpr good
open R5KFairFamilies (seed_ready initial_ready)
variable {o : OrderD} {ρ : Valuation} {k i L : ℕ} {Q : Declared.Order}
theorem test_ambient (x : Obj) : ¬Graph.Surj ambient x (atom 0) (atom 1) := by
  intro h
  obtain ⟨_,u,_⟩ := good_ambient.1.1
  obtain ⟨_,⟨_,m,_⟩,_⟩ := h.1.2 _ u
  have r := atom_fst (x := x) (readback.mp m).2.1
  have s := small_same Small.surjection.mat (update (seed 0 1) 2 x.1)
  simp (disch := decide) only [Actual,TrueAt,Real,Small.spec,out,comp_apply,seed,update_self,update_of_ne] at s
  exact no_test x.1 (s.mp (by rwa [r]))

theorem root_ambient (Q : Declared.Order) (x : Obj) : ¬R4Logic.root ambient Q x := by
  intro h
  obtain ⟨_,m,_⟩ := id h
  have r := atom_fst (x := x) (readback.mp m).2.1
  have s := small_same (bounded_matrix Q) (fun _ => x.1)
  simp only [Actual,TrueAt,Real,matrix_real,out,comp_apply] at s
  exact no_root Q x.1 (s.mp (by rwa [r]))

theorem good_closed (z : Core B o ρ Q i L w) (pay : Pay w (bank L k))
    (d : size Small.good.form ≤ L) (b : size Small.good.form < k) :
    ¬No B o ρ w (tr (seed (atom 0) (atom 1)) true Small.good.form) := by
  apply cols.no_neg _ _ (seed_ready w) z.lose pay d b
  simpa [tr_small_real Small.good.mat,Small.spec,seed] using good_ambient

theorem test_closed {u : Obj} (a : Avail w u) (z : Core B o ρ Q i L w) (pay : Pay w (bank L k))
    (d : size Small.surjection.form ≤ L) (b : size Small.surjection.form < k) :
    ¬Yes B o ρ w (tr (update (seed (atom 0) (atom 1)) 2 u) true Small.surjection.form) := by
  let τ := update (seed (atom 0) (atom 1)) 2 u
  have r : Ready w τ := by
    intro j; by_cases e : j = 2
    · simpa [τ,e] using a
    rw [show τ j = _ from update_of_ne e _ _]; exact seed_ready w _
  have t : N.Holds ambient τ (tr id true (.neg Small.surjection.form)) := by
    rw [tr_small_real (Matrix.neg Small.surjection.mat)]
    simpa [Formula.Real,Small.spec,τ,seed] using test_ambient u
  intro h
  apply cols.no_neg τ t r z.lose pay _ _
  · rw [No,tr_dual]; exact h
  · simpa only [size,R5KLogic.tr,← tr_dual _ true,N.depth_dual] using d
  simpa only [size,R5KLogic.tr,← tr_dual _ true,N.depth_dual] using b

theorem root_closed (z : Core B o ρ Q i L w) (pay : Pay w (bank L k))
    (d : (goal Q).depth ≤ L+1) (b : (goal Q).depth ≤ k) : ¬readout B o ρ Q w := by
  rintro ⟨P,u,e,_,a,h,t⟩
  rw [e,N.depth] at d b
  have g : N.Holds ambient (extend initial u) P.dual := by
    rw [N.holds_dual]
    intro m
    apply root_ambient Q u
    apply (t ambient).mp
    rwa [N.holds_map,id_comp]
  apply cols.closed_all (initial_ready a) g z.lose pay (by rw [N.depth_dual]; omega) (by rw [N.depth_dual]; omega)
  rwa [No,N.map_dual,N.dual_dual]

end R5KFairEnlarge
