import R5UpperSeeds

/-! Universal finite tests and a first application to trajectories with a
numerical ranking after their initial step. -/
set_option autoImplicit false
namespace R5UpperSeeds
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Sentence GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive
open Nat.Partrec (Code)

theorem transfer {M : Model} (facts : Facts M) [LinearOrder M.N] [Zero M.N]
    (R : RawModel M.pred) {P : Raw.Pred} (t : Raw.PRPred P)
    (ok : ∀ i, P RawModel.standardModel i) : ∀ i, P R i := by
  obtain ⟨a,h,v⟩ := t.pre Raw.PR.id.left
  let U := RawModel.standardModel
  have yes : ∀ i, ∃ j, standard (indexOf a) i j := by
    intro i
    refine ⟨0,(U.test _ _ _).mpr ((v U _).mpr ?_)⟩
    simpa only [U.left_pair] using ok i
  intro i
  obtain ⟨j,e⟩ := facts ⟨a,h,yes⟩ i
  have eq : P R (R.left (R.pair i j)) := (v R _).mp ((R.test a i j).mp e)
  rwa [R.left_pair] at eq

theorem compile {f : ℕ → ℕ} (p : Primrec f) :
    ∃ F : Raw.Func, Raw.PR F ∧ ∀ i, F RawModel.standardModel i = f i := by
  obtain ⟨a,h,e⟩ := compile_primrec (Primrec.nat_iff.mp p)
  refine ⟨fun R i => (R.total a h i).choose,⟨a,h,fun R i => (R.total a h i).choose_spec⟩,?_⟩
  intro i
  have t : (RawModel.standardModel.total a h i).choose ∈ a.eval i :=
    (RawModel.standardModel.total a h i).choose_spec
  rw [e,Part.mem_some_iff] at t
  exact t

theorem internal {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop}
    (R : RawModel W) {F : Raw.Func} (h : Raw.PR F) : Geo.Fn R.M (F R) := by
  obtain ⟨c,_,v⟩ := h
  apply R.M.graph
  intro x y hx hy
  exact (R.run_def c hx hy).of_eq fun i => (R.run_iff (v R (x i))).trans eq_comm

namespace Scan
variable (s : Scan)

theorem ranked {m : ℕ} {p : ℕ → Prop} {r : ℕ → ℕ}
    (a : PrimrecPred p) (b : Primrec r)
    (start : ∀ j, follows (zeroStep m) j → p j)
    (down : ∀ i j, follows i j → p i → p j ∧ r j < r i) : s.Stops m := by
  obtain ⟨d,hd⟩ := decision_exists (L := fun i _ => p i) (a.comp Primrec.fst)
  obtain ⟨F,hF,vF⟩ := compile b
  intro M G _ _ facts
  rintro ⟨f,u,g,sf,t⟩
  letI := M.num
  let A := G.ar
  have mem : Reals M (setOfReal M u) := ⟨u,rfl⟩
  obtain ⟨ord,z,R,sets⟩ := RawModel.of_raw A.raw A.linear A.zero A.succ A.pred (A.model.ti_with mem)
  obtain ⟨e₀,e₁,e₂⟩ := History.raw_agree A.raw R.toRaw
  have fn : Geo.Fn R.M f := by
    have ad : Geo.Ad R.M (setOfReal M u) := by rw [Geo.Ad,sets]; exact Definable.predicate _ _
    apply R.M.graph
    intro x y hx hy
    apply (ad.subst (Geo.Fn.pair hx hy)).of_eq
    intro i
    rw [←R.p,←e₂]
    exact g _ _
  let x := Raw.PR.id.left
  let y := Raw.PR.id.right
  have law := (x.rel y s.test.1).imp
    (((x.eq (Codes.numeral (zeroStep m))).imp (y.rel y hd.1)).and
      ((x.rel x hd.1).imp ((y.rel y hd.1).and ((hF.comp y).lt (hF.comp x)))))
  have actual := transfer facts R law (by
    intro i
    simp only [s.test.exact,hd.exact,vF,show RawModel.standardModel.toRaw = Raw.standardModel from rfl,
      num_nat]
    intro e
    exact ⟨fun h => start _ (h ▸ e),down _ _ e⟩)
  let P (i) := M.pred (indexOf d) i i
  have step (i) : (f i = num R.toRaw (zeroStep m) → P (f (R.M.S i))) ∧
      (P (f i) → P (f (R.M.S i)) ∧ F R (f (R.M.S i)) < F R (f i)) := by
    have h := actual (R.pair (f i) (f (R.M.S i)))
    simp only [R.left_pair,R.right_pair] at h
    apply h
    rw [←R.s,←e₁]
    exact t i
  have numEq (k) : num A.raw k = num R.toRaw k := by
    induction k with
    | zero => exact e₀
    | succ k ih => rw [num,num,ih,e₁]
  have init : f 0 = num R.toRaw (zeroStep m) := by
    rw [←R.z,←e₀,←numEq]; exact sf
  have all : ∀ i, P (f (R.M.S i)) := R.M.ind
    (R.relation _ (fn.comp R.M.idFn.succ) (fn.comp R.M.idFn.succ))
    ((step 0).1 init) (fun i ih => ((step _).2 ih).1)
  have k := (internal R hF).comp (fn.comp R.M.idFn.succ)
  have ad := R.M.ex (p := fun y i => F R (f (R.M.S i)) = y)
    (fun hy hi => (k.comp hi).eq hy)
  obtain ⟨_,⟨i,rfl⟩,least⟩ := R.M.least ad ⟨_,0,rfl⟩
  exact not_le.mpr (((step _).2 (all i)).2) (least _ ⟨R.M.S i,rfl⟩)

end Scan
end R5UpperSeeds
