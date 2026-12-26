import R5UpperSeedsModel

/-! Finitely many true ∀∃ tests can be checked on growing prefixes.
The new domain agrees on all standard numbers and keeps the comparison. -/
set_option autoImplicit false
namespace R5UpperSeeds
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Sentence OmegaY.PTO.Gap
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic R5AdmissibleDomain
open Nat.Partrec (Code)

structure Fact where
  c : Code
  ns : NoSearch c
  trueOnN : ∀ x, ∃ y, standard (indexOf c) x y

namespace Fact
variable (f : Fact) {N : Type} {W : ℕ → N → N → Prop}

def holds (W : ℕ → N → N → Prop) := ∀ x, ∃ y, W (indexOf f.c) x y

def sentence : Formula := .all 0 (.ex 1 (.rel (indexOf f.c) 0 1))

theorem valid (M : Model) : Valid M.pred (Reals M) f.sentence ↔ f.holds M.pred := by
  have eq (σ : ℕ → M.N) (η : ℕ → M.N → Prop) :
      f.sentence.Real M.pred (Reals M) σ η ↔ f.holds M.pred := by
    simp [sentence,Formula.real_all,Formula.Real,holds]
  obtain ⟨x⟩ := M.num
  obtain ⟨u⟩ := M.real
  exact ⟨fun h => (eq _ _).mp (h (fun _ => x) (fun _ => setOfReal M u) (fun _ => ⟨u,rfl⟩)),
    fun h σ η _ => (eq σ η).mpr h⟩

variable [LinearOrder N] [Zero N]

def checks (W : ℕ → N → N → Prop) (i b : N) :=
  ∀ x, x ≤ i → ∃ y, y < b ∧ W (indexOf f.c) x y

theorem pr : Raw.PRPred (fun {_} _ _ {W} R a => f.checks W (R.left a) (R.right a)) := by
  have t := (Raw.PR.id.left.right.rel Raw.PR.id.right f.ns).exBound Raw.PR.id.left.right
  refine (t.allBound Raw.PR.id.left.succ).of_iff ?_
  intro N o z W R a
  simp only [checks,R.left_pair,R.right_pair,R.s,R.M.lt_next_iff]

theorem standardChecks (i : ℕ) : ∃ b, f.checks standard i b := by
  choose g h using f.trueOnN
  obtain ⟨b,u⟩ := ((Set.finite_Iic i).image g).bddAbove
  exact ⟨b+1,fun x hx => ⟨g x,Nat.lt_succ_of_le (u ⟨x,hx,rfl⟩),h x⟩⟩

end Fact

def Facts (M : Model) := ∀ f : Fact, f.holds M.pred

def Restriction (d k : Code) (s : Set Fact) :=
  ∀ {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (_ : RawModel W) (i : N),
    W (indexOf k) i i ↔ W (indexOf d) i i ∧ ∀ f ∈ s, ∃ b, f.checks W i b

theorem restrictFacts (d : Code) {s : Set Fact} (fin : s.Finite) :
    ∃ k, Restriction d k s := by
  induction s, fin using Set.Finite.induction_on with
  | empty => exact ⟨d,by intro N o z W R i; simp⟩
  | @insert f t _ _ ih =>
    obtain ⟨j,hj⟩ := ih
    obtain ⟨k,hk⟩ := Codes.filterCode j f.pr
    refine ⟨k,?_⟩
    intro N o z W R i
    simp only [hk R,hj R,R.left_pair,R.right_pair,Set.forall_mem_insert]
    tauto

namespace Restriction
variable {d k : Code} {s : Set Fact} (h : Restriction d k s)
include h

theorem standardEq (i : ℕ) : standard (indexOf k) i i ↔ standard (indexOf d) i i :=
  (h RawModel.standardModel i).trans (and_iff_left (fun f _ => f.standardChecks i))

theorem recover {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)
    (big : ∀ x, ∃ i, W (indexOf k) i i ∧ x ≤ i) :
    (∀ f ∈ s, f.holds W) ∧ (∀ i, W (indexOf k) i i ↔ W (indexOf d) i i) := by
  have ck (x) (f) (u : f ∈ s) : ∃ b, f.checks W x b := by
    obtain ⟨i,a,l⟩ := big x
    obtain ⟨b,g⟩ := ((h R i).mp a).2 f u
    exact ⟨b,fun y v => g y (v.trans l)⟩
  refine ⟨?_,fun i => (h R i).trans (and_iff_left (ck i))⟩
  intro f u x
  obtain ⟨_,g⟩ := ck x f u
  obtain ⟨y,_,w⟩ := g x le_rfl
  exact ⟨y,w⟩

open Codes

theorem eliminate {M : Model} (G : Local.Ground M) (r : ℕ)
    (lin : IsStrictTotalOrder {x // inside M.pred (indexOf d) x}
      (fun x y => M.pred r x.val y.val))
    (cond : (∀ f ∈ s, f.holds M.pred) →
      Descent.OnDomain M.pred (Reals M) (some (indexOf d)) r) :
    IsStrictTotalOrder {x // inside M.pred (indexOf k) x}
      (fun x y => M.pred r x.val y.val) ∧
    Descent.OnDomain M.pred (Reals M) (some (indexOf k)) r := by
  letI := M.num
  let A := G.ar
  obtain ⟨U,u⟩ := A.model.existsSet
  obtain ⟨ord,z,R,_⟩ := RawModel.of_raw A.raw A.linear A.zero A.succ A.pred (A.model.ti_with u)
  let toD (x : {x // inside M.pred (indexOf k) x}) : {x // inside M.pred (indexOf d) x} :=
    ⟨x.val,((h R _).mp x.property).1⟩
  refine ⟨{irrefl := fun x => lin.irrefl (toD x),
           trans := fun x y z => lin.trans (toD x) (toD y) (toD z),
           trichotomous := fun x y a b => Subtype.ext (congrArg (fun t : {x // inside M.pred (indexOf d) x} => t.val)
             (lin.trichotomous (toD x) (toD y) a b))},?_⟩
  intro Y a prog x dx
  by_contra nx
  obtain ⟨o',z',B,sets⟩ := RawModel.of_raw A.raw A.linear A.zero A.succ A.pred (A.model.ti_with a)
  let p (j : M.N) := inside M.pred (indexOf k) j ∧ ¬Y j
  have y : Geo.Ad B.M Y := by rw [Geo.Ad,sets]; exact Definable.predicate _ _
  have ad : Geo.Ad B.M p := (B.relation _ B.M.idFn B.M.idFn).and y.neg
  have live : ∀ j, p j → ∃ i, p i ∧ M.pred r i j := by
    intro j hj
    by_contra ex
    apply hj.2 (prog j hj.1 ?_)
    exact fun i hi e => not_not.mp (fun n => ex ⟨i,⟨hi,n⟩,e⟩)
  have big := unbounded B.M ad (B.relation r) ⟨x,dx,nx⟩
    (fun x hx => lin.irrefl (toD ⟨x,hx.1⟩))
    (fun x y z i j t => lin.trans (toD ⟨x,i.1⟩) (toD ⟨y,j.1⟩) (toD ⟨z,t.1⟩)) live
  obtain ⟨laws,eq⟩ := h.recover B (fun i => by
    obtain ⟨j,hj,l⟩ := big i
    exact ⟨j,hj.1,l⟩)
  apply nx (cond laws Y a ?_ x ((eq x).mp dx))
  exact fun i hi prev => prog i ((eq i).mpr hi) (fun j hj => prev j ((eq j).mp hj))

end Restriction

/-- Compactness is used only for a fixed sentence. The checks are allowed
to depend on the external seed and the proof. -/
theorem finiteFacts (p : Formula) (a : ∀ (M : Model) (G : Local.Ground M),
    RealClock.Scheme G → HasW G → Facts M → Valid M.pred (Reals M) p) :
    ∃ s : Set Fact, s.Finite ∧ ∀ (M : Model) (G : Local.Ground M),
      RealClock.Scheme G → HasW G → (∀ f ∈ s, f.holds M.pred) → Valid M.pred (Reals M) p := by
  let F := fun f : Fact => liftFormula f.sentence
  have proof : Derives (calculus base woAll) (S ∪ Set.range F) (liftFormula p) := by
    apply OneY.PairPTO.ACA.Second.complete
    intro U _ V D ne b g
    obtain ⟨s,c⟩ := (Tagged.T_models (d := 0) ne).mp (fun a d => g a (.inl (low d)))
    obtain ⟨G⟩ := Local.ground ((base_iff s ne).mp b) c
    have sch := (RealClock.Syntax.all_iff G).mp fun q =>
      (Tagged.statement_iff s ne _).mp (g _ (.inl (.inl (.inr ⟨q,rfl⟩))))
    have w := (order_eval G).mp ((Tagged.statement_iff s ne _).mp (g _ (.inl (.inr rfl))))
    exact (lift_valid s ne p).mpr (a _ G sch w (fun f => (f.valid _).mp
      ((lift_valid s ne _).mp (g _ (.inr ⟨f,rfl⟩)))))
  obtain ⟨t,fin,sub,h⟩ := proof.support
  let I := {x // x ∈ t ∩ Set.range F}
  have pre : ∀ i : I, ∃ f, F f = i.val := fun i => i.property.2
  choose pick eq using pre
  letI : Finite I := fin.inter_of_left _
  refine ⟨Set.range pick,Set.finite_range _,?_⟩
  intro M G sch w u
  apply (lift_back M _).mp
  apply sound h (base_back G.ar.model)
  intro q m
  rcases sub m with j|j
  · exact validates G sch w _ j
  let i : I := ⟨q,m,j⟩
  rw [show q = F (pick i) from (eq i).symm]
  exact (lift_back M _).mpr (((pick i).valid _).mpr (u _ ⟨i,rfl⟩))

namespace Codes
variable {d : Code} (c : Codes)

theorem discharge (h : c.Cert (indexOf d))
    (stop : ∀ (M : Model) (G : Local.Ground M), RealClock.Scheme G → HasW G →
      Facts M → ¬ c.Run G) :
    ∃ k : Code, (∀ i, standard (indexOf k) i i ↔ standard (indexOf d) i i) ∧
      (∀ {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (_ : RawModel W)
        (i : N), W (indexOf k) i i → W (indexOf d) i i) ∧
      Proves (some (indexOf k)) (indexOf c.r) := by
  obtain ⟨s,fin,partialProof⟩ := finiteFacts
    (Descent.declaredWO (some (indexOf d)) (indexOf c.r)) (by
      intro M G a w f σ η _
      letI := M.num
      apply (Descent.declared_real G.ar.model _ _).mpr
      obtain ⟨Y,y⟩ := G.ar.model.existsSet
      obtain ⟨ord,z,R,_⟩ := RawModel.of_raw G.ar.raw G.ar.linear G.ar.zero G.ar.succ G.ar.pred
        (G.ar.model.ti_with y)
      exact ⟨c.linear R _ (h R),not_not.mp fun bad => stop M G a w f (c.run_of_failure h G bad)⟩)
  obtain ⟨k,hk⟩ := restrictFacts d fin
  refine ⟨k,hk.standardEq,fun R i u => ((hk R i).mp u).1,?_⟩
  apply (semantics (.low (embed (Descent.declaredWO (some (indexOf k)) (indexOf c.r)) id id))).mpr
  intro M G a w ρ
  letI := M.num
  apply (embed_eval _ _ _ _).mpr
  apply (Descent.declared_real G.ar.model _ _).mpr
  obtain ⟨Y,y⟩ := G.ar.model.existsSet
  obtain ⟨ord,z,R,_⟩ := RawModel.of_raw G.ar.raw G.ar.linear G.ar.zero G.ar.succ G.ar.pred
    (G.ar.model.ti_with y)
  apply hk.eliminate G _ (c.linear R _ (h R))
  intro u
  exact ((Descent.declared_real G.ar.model _ _).mp
    (partialProof M G a w u ρ.n (fun _ => Y) (fun _ => y))).2

end Codes
end R5UpperSeeds
