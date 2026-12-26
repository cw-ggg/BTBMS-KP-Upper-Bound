import R5TRRankCode

/-! Interpret the four fixed readers in the very same raw arithmetic as moveCode. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5TRRank
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Sentence GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive R5UpperSeeds Encodable
open Nat.Partrec (Code)

structure Reader (f : ℕ → ℕ) where
  c : Code
  ns : NoSearch c
  spec : ∀ x, c.eval x = Part.some (f x)

namespace Reader
variable {f : ℕ → ℕ} {N : Type} {W : ℕ → N → N → Prop}

noncomputable def make (h : Primrec f) : Reader f :=
  let a := compile_primrec (Primrec.nat_iff.mp h)
  ⟨a.choose,a.choose_spec.1,a.choose_spec.2⟩

noncomputable def get (p : Reader f) (A : Raw W) (x : N) : N := (A.total p.c p.ns x).choose

theorem pr (p : Reader f) : Raw.PR (fun R => p.get R.toRaw) :=
  ⟨p.c,p.ns,fun R x => (R.total p.c p.ns x).choose_spec⟩

theorem exact (p : Reader f) (x : ℕ) : p.get RawModel.standardModel.toRaw x = f x := by
  have t : p.get RawModel.standardModel.toRaw x ∈ p.c.eval x :=
    (RawModel.standardModel.total p.c p.ns x).choose_spec
  rw [p.spec,Part.mem_some_iff] at t
  exact t

theorem agree (p : Reader f) (A B : Raw W) : p.get A = p.get B := by
  funext x
  apply A.functional p.c x _ _ (A.total p.c p.ns x).choose_spec
  rw [←A.graph,B.graph]; exact (B.total p.c p.ns x).choose_spec
end Reader

noncomputable def down := Reader.make child_pr
noncomputable def label := Reader.make parent_pr
noncomputable def host := Reader.make number_pr
noncomputable def level := Reader.make rank_pr
noncomputable def history (m : ℕ) := (decision_exists (cert_pr m)).choose

theorem history_test (m : ℕ) : Decision (history m) (cert m) := (decision_exists (cert_pr m)).choose_spec

variable {M : Model} {m : ℕ}

def Bound (m : ℕ) (A : Raw M.pred) (x : M.N) := ∀ a r : M.N,
  let H := down.get A (A.pair x a)
  ¬ M.pred lessIndex (num A (m-1)) (level.get A H) ∧
    (label.get A (A.pair H r) = host.get A a →
      M.pred lessIndex (level.get A (down.get A (A.pair H r))) (level.get A H))

section Transfer
variable (facts : Facts M) [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
include facts R

theorem initial (m : ℕ) : ∃ i, M.pred (indexOf (history m)) i (num R.toRaw (start m)) := by
  let seed := Codes.numeral (start m)
  let nil := Codes.numeral (encode ([] : List ℕ))
  refine ⟨_,transfer facts R (nil.rel seed (history_test m).1) ?_ R.zero⟩
  intro t
  simp only [(history_test m).exact, show RawModel.standardModel.toRaw = Raw.standardModel from rfl,
    num_nat,cert_seed]

theorem advance {i x y n : M.N} (h : M.pred (indexOf (history m)) i x)
    (step' : M.pred (indexOf moveCode) (R.pair x n) y) :
    ∃ j, M.pred (indexOf (history m)) j y := by
  have u := Raw.PR.id.left.left
  have v := Raw.PR.id.left.right
  have law := (u.left.rel u.right (history_test m).1).imp
    (((u.right.pair v.left).rel v.right moveTest.1).imp
      (Raw.PR.id.right.rel v.right (history_test m).1))
  have t := transferEx facts R law (by
    intro z
    let U := RawModel.standardModel
    have aux (k a b l : ℕ) : ∃ j, cert m k a → move (Nat.pair a l) b → cert m j b := by
      by_cases h' : cert m k a ∧ move (Nat.pair a l) b
      · obtain ⟨j,ok⟩ := cert_next h'.1 h'.2
        exact ⟨j,fun _ _ => ok⟩
      exact ⟨0,fun h₁ h₂ => (h' ⟨h₁,h₂⟩).elim⟩
    obtain ⟨j,ok⟩ := aux (U.left (U.left z)) (U.right (U.left z)) (U.right (U.right z))
      (U.left (U.right z))
    refine ⟨j,?_⟩
    simp only [(history_test m).exact,moveTest.exact]
    simp only [show Nat.pair = RawModel.standardModel.pair from rfl, RawModel.standardModel.left_pair,
      RawModel.standardModel.right_pair]
    exact ok)
  obtain ⟨j,ok⟩ := t (R.pair (R.pair i x) (R.pair n y))
  simp only [R.left_pair,R.right_pair] at ok
  exact ⟨j,ok h step'⟩

theorem read_bound {i x : M.N} (h : M.pred (indexOf (history m)) i x) :
    Bound m R.toRaw x := by
  have u := Raw.PR.id.left
  have a := Raw.PR.id.right.left
  have r := Raw.PR.id.right.right
  have H := down.pr.comp (u.right.pair a)
  have J := down.pr.comp (H.pair r)
  have law := (u.left.rel u.right (history_test m).1).imp
    (((Codes.numeral (m-1)).lt (level.pr.comp H)).neg.and
      (((label.pr.comp (H.pair r)).eq (host.pr.comp a)).imp
        ((level.pr.comp J).lt (level.pr.comp H))))
  have t := transfer facts R law (by
    intro z
    let U := RawModel.standardModel
    simp only [(history_test m).exact,Reader.exact]
    intro e
    have v := cert_sound e (U.left (U.right z)) (U.right (U.right z))
    rw [show num RawModel.standardModel.toRaw (m-1) = m-1 from num_nat _]
    exact ⟨not_lt.mpr v.1,v.2⟩)
  intro a r
  have v := t (R.pair (R.pair i x) (R.pair a r))
  simp only [R.left_pair,R.right_pair] at v
  rw [R.less]
  exact v h

end Transfer

/-- Every graph witness of a trajectory, at every internal time. -/
theorem all_times (facts : Facts M) (G : Local.Ground M) (f : M.N → M.N) (u : M.R)
    (graph : ∀ i x, M.lower (G.pack i x) u ↔ f i = x)
    (init : f G.zero = num G.ar.raw (start m))
    (step' : ∀ i, ∃ n, M.pred (indexOf moveCode) (G.pack (f i) n) (f (G.succ i))) :
    ∀ i, (∃ j, M.pred (indexOf (history m)) j (f i)) ∧ Bound m G.ar.raw (f i) := by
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
    exact graph _ _
  have numEq (k) : num A.raw k = num R.toRaw k := by
    induction k with
    | zero => exact e₀
    | succ k ih => rw [num,num,ih,e₁]
  have ok : ∀ i, ∃ j, M.pred (indexOf (history m)) j (f i) := by
    apply R.M.ind (R.M.ex (p := fun i j => M.pred (indexOf (history m)) j (f i))
      (fun hi hj => R.relation _ hj (fn.comp hi)))
    · rw [←R.z,←e₀,init,numEq]
      exact initial facts R m
    rintro i ⟨j,hj⟩
    obtain ⟨n,hn⟩ := step' i
    change M.pred _ (A.raw.pair _ n) (f (A.raw.S _)) at hn
    rw [e₂,e₁,R.s] at hn
    exact advance facts R hj hn
  intro i
  refine ⟨ok i,?_⟩
  change Bound m A.raw _
  unfold Bound
  rw [numEq,e₂,down.agree A.raw R.toRaw,label.agree A.raw R.toRaw,
    level.agree A.raw R.toRaw,host.agree A.raw R.toRaw]
  exact read_bound facts R (ok i).choose_spec

theorem bounded_num (G : Local.Ground M) (b : ℕ) (x : M.N)
    (h : ¬ M.pred lessIndex (num G.ar.raw b) x) : ∃ d ≤ b, x = num G.ar.raw d := by
  induction b with
  | zero => exact ⟨0,le_rfl,G.ar.linear.trichotomous _ _ (G.ar.zero x) h⟩
  | succ b ih =>
    by_cases small : M.pred lessIndex x (num G.ar.raw (b+1))
    · obtain ⟨d,l,e⟩ := ih (fun a => (G.ar.succ _ _).mpr a small)
      exact ⟨d,Nat.le_succ_of_le l,e⟩
    exact ⟨b+1,le_rfl,G.ar.linear.trichotomous _ _ small h⟩

def FiniteGrades (m : ℕ) (G : Local.Ground M) (x : M.N) := ∀ a : M.N,
  let A := G.ar.raw
  let H := down.get A (G.pack x a)
  ∃ d ≤ m-1, level.get A H = num A d ∧
    ∀ r : M.N, label.get A (G.pack H r) = host.get A a →
      ∃ k < d, level.get A (down.get A (G.pack H r)) = num A k

theorem finite {G : Local.Ground M} {x : M.N} (h : Bound m G.ar.raw x) : FiniteGrades m G x := by
  intro a
  obtain ⟨d,le,e⟩ := bounded_num G _ _ (h a G.zero).1
  refine ⟨d,le,e,?_⟩
  intro r eq
  have lt := (h a r).2 eq
  rw [e] at lt
  cases d with
  | zero => exact (G.ar.zero _ lt).elim
  | succ d =>
    obtain ⟨k,l,u⟩ := bounded_num G d _ (fun v => (G.ar.succ _ _).mpr v lt)
    exact ⟨k,Nat.lt_succ_of_le l,u⟩

/-- The original trajectory with unchanged witnesses and a standard finite range
of possible grades at *all* its internal times and addresses. -/
theorem trajectory (facts : Facts M) (G : Local.Ground M) (h : Trajectory m G) :
    ∃ (f : M.N → M.N) (u : M.R), (∀ i x, M.lower (G.pack i x) u ↔ f i = x) ∧
      f G.zero = num G.ar.raw (start m) ∧
      (∀ i, ∃ n, M.pred (indexOf moveCode) (G.pack (f i) n) (f (G.succ i))) ∧
      ∀ i, FiniteGrades m G (f i) := by
  obtain ⟨f,u,hg,hs,ht⟩ := h
  exact ⟨f,u,hg,hs,ht,fun i => finite (all_times facts G f u hg hs ht i).2⟩

end R5TRRank
