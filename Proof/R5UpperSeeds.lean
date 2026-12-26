import R5UpperSeedsHistory
import R5UpperSeedsFacts

/-! From absence of a real following the original finite histories
in each S model to proofs on the actual shortest-history domains. -/
set_option autoImplicit false
namespace R5UpperSeeds
open R5AdmissibleDomain BTBMS
open R4Forest.Histories (value)
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open Primitive OmegaY.PTO.Sentence
open Nat.Partrec (Code)

/-- In particular no correctness requirement on e is expressed by a
well-order or by a proof in the object calculus. -/
structure Scan where
  e : Code
  test : Decision e follows

namespace Scan
variable (s : Scan) {m : ℕ}

def Run (m : ℕ) {M : Model} (G : Local.Ground M) :=
  ∃ (f : M.N → M.N) (u : M.R),
    (∀ i x, M.lower (G.pack i x) u ↔ f i = x) ∧ f G.zero = num G.ar.raw (zeroStep m) ∧
    ∀ i, M.pred (indexOf s.e) (f i) (f (G.succ i))

def Stops (m : ℕ) : Prop :=
  ∀ (M : Model) (G : Local.Ground M), RealClock.Scheme G → HasW G → Facts M → ¬ s.Run m G

private def tests (t : Tests m) {w : Code} (hw : Decision w weak) : Codes :=
  ⟨t.d,t.r,w,s.e,t.domain_test.1,t.prior_test.1,hw.1,s.test.1,zeroStep m⟩

private theorem standardCheck (t : Tests m) {w : Code} (hw : Decision w weak) (i : ℕ) :
    ∃ b, (s.tests t hw).checked RawModel.standardModel i b := by
  obtain ⟨b,hb⟩ := uniform i
  refine ⟨b,?_⟩
  intro x hx y hy z hz
  simp only [Codes.check,Codes.dom,Codes.lt,Codes.cover,Codes.step,tests,t.domain_test.exact,
    t.prior_test.exact,hw.exact,s.test.exact,show RawModel.standardModel.toRaw =
      Raw.standardModel from rfl,num_nat]
  intro dx
  have uniq {i j : ℕ} {a b : Forest} (di : domain m i) (dj : domain m j)
      (hi : value i = some a) (hj : value j = some b) (e : a = b) : i = j := by
    obtain ⟨v,rfl⟩ := (domain_iff m i).mp di
    obtain ⟨u,rfl⟩ := (domain_iff m j).mp dj
    exact congrArg code (Subtype.ext (Option.some.inj ((value_code _).symm.trans
      (hi.trans ((congrArg some e).trans (hj.symm.trans (value_code _)))))))
  obtain ⟨a,vx,l,_⟩ := id dx
  refine ⟨fun e => e.2 e.1,(weak_iff vx (zeroStep_value m)).mpr l,?_⟩
  intro dy
  obtain ⟨d,vy,_,_⟩ := id dy
  refine ⟨?_,?_,hb _ hx _ hy _ hz⟩
  · rw [prior_iff vx vy,prior_iff vy vx]
    exact fun e f => uniq dx dy vx vy (le_antisymm (not_lt.mp f) (not_lt.mp e))
  · rintro ⟨g,vz,_,_⟩
    rw [prior_iff vx vy,prior_iff vy vz,prior_iff vx vz]
    exact lt_trans

/-- The domain is guarded. The comparison is exactly the original index
of t, also in nonstandard models. -/
theorem proof {w : Code} (hw : Decision w weak) (t : Tests m) (h : s.Stops m) :
    ∃ q : Program m, q.r = indexOf t.r ∧ q.claim ∧
      ∀ {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (_ : RawModel W)
        (i : N), W q.d i i → W (indexOf t.d) i i := by
  let c := s.tests t hw
  obtain ⟨old,hd⟩ := c.guard
  obtain ⟨d,e,sub,proof⟩ := c.discharge (d := old) hd h
  have eq : OmegaY.PTO.Gap.Descent.inside standard (some (indexOf d)) = domain m := by
    funext i
    apply propext
    change standard (indexOf d) i i ↔ _
    rw [e,hd RawModel.standardModel]
    exact (and_iff_left (s.standardCheck t hw i)).trans (t.program.dom i)
  have edge : ComputablePred (fun z : ℕ × ℕ =>
      OmegaY.PTO.Gap.Descent.restrict standard (some (indexOf d)) (indexOf t.r) z.1 z.2) := by
    unfold OmegaY.PTO.Gap.Descent.restrict
    rw [eq,t.prior_test.exact]
    exact ((t.domain_pr.comp Primrec.fst).and ((t.domain_pr.comp Primrec.snd).and
      (t.prior_pr.comp Primrec.fst Primrec.snd))).computablePred
  exact ⟨⟨indexOf d,indexOf t.r,eq.symm ▸ t.domain_pr.computablePred,edge,
    fun i => Iff.of_eq (congrFun eq i),t.program.rel⟩,rfl,proof,
    fun R i u => ((hd R i).mp (sub R i u)).1⟩

end Scan
end R5UpperSeeds
