import R5KFairRegularSource
/-! Three original non-source exits, including unrestricted candidates. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairRegular
open R5KFairCompile hiding member
open Function R5KLogic R5KLowerGap R5KFairFamilies
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KLowerRestart.FairRun (X graph)

variable {w : World} {o : OrderD} {ρ : Valuation} {k i L : ℕ} {Q : Declared.Order}

theorem good_reg : NumberSet V small ∧ Head.Ord V large ∧ ¬Index.Zero V large := by
  have s := absolute Small.good.mat (seed small large)
  simp only [Real,Sat,Small.spec,comp_apply,seed,update_self,update_of_ne (by decide : (0:ℕ) ≠ 1)] at s
  exact s.mpr good

theorem test_reg (x : U) : ¬Graph.Surj V x small large := by
  have s := absolute Small.surjection.mat (update (seed small large) 2 x)
  simp (disch := decide) only [Real,Sat,Small.spec,comp_apply,seed,update_self,update_of_ne] at s
  exact fun h => no_test x.val (s.mp h)

theorem root_reg (Q : Declared.Order) (x : U) : ¬R4Logic.root V Q x := by
  have s := absolute (bounded_matrix Q) (fun _ => x)
  simp only [Real,Sat,matrix_real,comp_apply] at s
  exact fun h => no_root Q x.val (s.mp h)

theorem small_same {p : Formula} (m : Matrix true p) (τ : ℕ → U) :
    p.Real ambient (fun _ => True) (out τ) (fun _ _ => False) ↔ Real τ p := by
  have r := bounded_ambient τ (tr_small m id true)
  rwa [tr_small_real m,tr_small_real m,comp_id,comp_id] at r

theorem good_ambient : NumberSet ambient (atom 0) ∧ Head.Ord ambient (atom 1) ∧
    ¬Index.Zero ambient (atom 1) := by
  have s := small_same Small.good.mat (seed small large)
  simp only [Real,Small.spec,out,comp_apply,seed,update_self,update_of_ne (by decide : (0:ℕ) ≠ 1)] at s
  exact s.mpr good_reg

theorem test_ambient (x : Obj) : ¬Graph.Surj ambient x (atom 0) (atom 1) := by
  intro h
  obtain ⟨_,u,_⟩ := good_ambient.1.1
  obtain ⟨_,⟨_,m,_⟩,_⟩ := h.1.2 _ u
  have r : Reg x := m.1
  have s := small_same Small.surjection.mat (update (seed small large) 2 ⟨x,r⟩)
  simp (disch := decide) only [Real,Small.spec,out,comp_apply,seed,update_self,update_of_ne] at s
  exact test_reg ⟨x,r⟩ (s.mp h)

theorem root_ambient (Q : Declared.Order) (x : Obj) : ¬R4Logic.root ambient Q x := by
  intro h
  obtain ⟨_,m,_⟩ := id h
  have r : Reg x := m.1
  have s := small_same (bounded_matrix Q) (fun _ => ⟨x,r⟩)
  simp only [Real,matrix_real,out,comp_apply] at s
  exact root_reg Q ⟨x,r⟩ (s.mp h)

theorem good_closed (z : Core B o ρ Q i L w) (pay : Pay w (bank L k))
    (d : size Small.good.form ≤ L) (b : size Small.good.form < k) :
    ¬No B o ρ w (tr (seed (atom 0) (atom 1)) true Small.good.form) := by
  apply family.no_neg _ _ (seed_ready w) z.lose pay d b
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
  apply family.no_neg τ t r z.lose pay _ _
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
  apply family.closed_all (initial_ready a) g z.lose pay (by rw [N.depth_dual]; omega) (by rw [N.depth_dual]; omega)
  rwa [No,N.map_dual,N.dual_dual]

end R5KFairRegular
