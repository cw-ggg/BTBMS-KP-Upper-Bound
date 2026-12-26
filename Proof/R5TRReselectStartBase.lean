import R5TRReselectStartGate
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRReselectStart.Port
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}

namespace R5TRAssembly
structure Start (f : Frame path R) (facts : Facts M) where
  w : HasW G
  W : Window G
  F : M.F
  L : M.F
  P : Axis M
  H : M.F
  writes : Gate f (axis W) F
  price : Price W F f P
  tails : Terminal W f L
  chart : Chart G (R5TRBooks.cells W) (Rule W F f (R5TRBooks.compare W f L) P) H

variable (f : Frame path R) (facts : Facts M) (w : HasW G) (sch : RealClock.Scheme G)
local notation "T" => _root_.R5TRAssembly.Start.actual f facts w sch
open R5TRClosedSelect (alternative writes rowAt bad)

/-- 选表直接取筛后选择。重新缩小费率的支持域，比较关系按定义不变。 -/
def Start.actual : Start f facts := by
  have h := (alternative f facts w sch).choose_spec.choose_spec.1
  exact ⟨w,(T).W,R5TRClosedSelect.writes T,(T).L,_,(alternative f facts w sch).choose,gate T,
    R5TRPrice.certified f (T).W (R5TRClosedSelect.writes T) w,(T).tails,h⟩

local notation "A" => Start.actual f facts w sch

def first (a : Start f facts) : Axis M :=
  let t := event G G.zero false
  let b := free G (G.numeral G.zero)
  ⟨fun x => (M.upper x (domain a.W a.F f) ∧ ∀ u, (old G).has u → (old G).lt u t →
    G.edge (selected a.W a.H) u x) ∧ Tag f x (pos f t x) b,
    Less f (R5TRBooks.compare a.W f a.L) t⟩

theorem firstEq : first f facts A = R5TRClosedSelect.initial T := by
  refine Eq.trans ?_ (rowAt T (A).H)
  refine axisEq ?_ (fun _ _ => Iff.rfl)
  intro x
  simp only [first,Row,BeforeCut,selectedAt]
  rfl

end R5TRAssembly
open _root_.R5TRReselectStart.Port.R5TRAssembly

theorem badFirst {M : Model} {G : Ground M} [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred}
    {m : ℕ} {path : R5TRClock.Path m G} (f : Frame path R) (facts : Facts M)
    (w : HasW G) (sch : RealClock.Scheme G) : Bad G (first f facts (Start.actual f facts w sch)) := by
  rw [firstEq]
  exact R5TRClosedSelect.bad f facts w sch
end
end R5TRReselectStart.Port
