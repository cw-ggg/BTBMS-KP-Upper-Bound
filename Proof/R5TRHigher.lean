import R5TRHigherBase
import R5TRHigherFirst
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace R5TRHigher
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres
noncomputable section
variable {M : Model} {G : Ground M}

variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} {f : Frame path R} {B : Table G} {C : Run G} {n : ℕ}
  {D : Frozen G} {A : Axis M} {s t x y b : M.R}
variable {W : Window G} {F : M.F} {facts : Facts M}

/-- The first point is R₁. The next right summand is precisely the cut
component of the recursive clock in that step of the original plan. -/
def History (P : Plan G) (base : Stage G) : ℕ → Stage G → Axis M → Prop :=
  Nat.rec (motive:=fun _ => Stage G → Axis M → Prop)
    (fun s E => s = base ∧ E = point G)
    (fun i prev s E => ∃ u Z K, prev u Z ∧ Chart G (P.clock i u) (P.rule i u) K ∧
      s = u.next (P.rows i u) K ∧ E = sum G Z (cuts G u.colors (P.rows i u).colors))

omit [LinearOrder M.N] [Zero M.N] in
theorem history {P : Plan G} {base s : Stage G} (d : P.Done base n s) :
    ∃ E, History P base n s E := by
  induction n generalizing s with
  | zero => exact ⟨_,d,rfl⟩
  | succ i ih =>
    obtain ⟨u,K,g,k,rfl⟩ := d
    obtain ⟨Z,z⟩ := ih g
    exact ⟨_,u,Z,K,z,k,rfl,rfl⟩

/-- `selected` is read from the reached stage. The bottom registration chart
is a separate fixed parameter, even after further cut charts are pushed. -/
structure Spec (W : Window G) (F : M.F) (f : Frame path R) (facts : Facts M) where
  base : Stage G
  selected : ℕ → Stage G → M.F
  rule : ℕ → Stage G → M.F → M.R → M.R → Prop
  initial : base.colors = point G

namespace Spec
variable (J : Spec W F f facts)

def plan : Plan G := ⟨axis W,fun i s => (frozen W f facts).rows f i (J.selected i s),J.rule⟩

structure LocalLaws : Prop where
  lower : ∀ i, i < m-1 → ∀ s, J.plan.Done J.base i s → Paid s.colors → Lower (M:=M) (J.rule i s)
  data : ∀ i, i < m-1 → ∀ s E, History J.plan J.base i s E → Paid s.colors → Paid E →
    Prepared W F f facts i (J.selected i s) s.colors E

def Final := ∀ s, J.plan.Done J.base (m-1) s → Paid s.colors →
    ∃ T : R5TRTerminal.Tables G, T.D.signs = J.plan.names ∧
      Nonempty (T.Blocks f) ∧ T.History f

theorem init : Paid J.base.colors := by rw [J.initial]; exact pointPaid G

variable {J}

/-- By external induction even the whole prefix of cut clocks is paid,
using only earlier instances of the local data. The target grade is absent. -/
theorem pastPaid (w : HasW G) (c : Chart G (axis W) (Update f) F) (a : J.LocalLaws)
    {s : Stage G} {E : Axis M} (e : History J.plan J.base n s E) (l : n ≤ m-1) :
    Paid s.colors ∧ Paid E := by
  induction n generalizing s E with
  | zero =>
    change s = J.base ∧ E = point G at e
    rw [e.1,e.2]; exact ⟨J.init,pointPaid G⟩
  | succ i ih =>
    obtain ⟨u,Z,K,d,_,rfl,rfl⟩ := e
    obtain ⟨p,b⟩ := ih d (Nat.le_of_succ_le l)
    have data := a.data _ l u Z d p b
    have new : Paid (J.plan.rows i u).colors := data.paid w c
    exact ⟨sumPaid G _ _ p new,sumPaid G _ _ b (cutsPaid G _ _ w p new)⟩

theorem step (w : HasW G) (c : Chart G (axis W) (Update f) F) (a : J.LocalLaws)
    (i : ℕ) (l : i < m-1) (s : Stage G) (d : J.plan.Done J.base i s) (p : Paid s.colors) :
    (J.plan.rows i s).FiniteRows ∧ Nonempty (f.Physical i (J.plan.rows i s)) ∧
      Lower (M:=M) (J.plan.rule i s) := by
  obtain ⟨E,e⟩ := history d
  have v := a.data i l s E e p (pastPaid w c a e l.le).2
  exact ⟨(frozen W f facts).finite f i _ facts,v.physical w c,a.lower i l s d p⟩

theorem through (sch : RealClock.Scheme G) (w : HasW G) (c : Chart G (axis W) (Update f) F)
    (a : J.LocalLaws) (i : ℕ) (l : i ≤ m-1) : ∃ s, J.plan.Done J.base i s ∧ Paid s.colors := by
  apply J.plan.through sch w _ _ (axisPaid W) J.init
  intro j t s d p
  obtain ⟨r,⟨v⟩,u⟩ := step w c a j (t.trans_le l) s d p
  exact ⟨r,⟨(f.layer facts v).receipt (falls path facts)⟩,u⟩

def construction (w : HasW G) (c : Chart G (axis W) (Update f) F) (a : J.LocalLaws)
    (hm : 2 ≤ m) (last : J.Final) : f.Construction :=
  R5TRTerminal.construction f w facts hm
    ⟨J.plan,J.base,axisPaid W,J.init,step w c a,last⟩
end Spec
end
end R5TRHigher
