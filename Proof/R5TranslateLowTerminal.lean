import R5TranslateLowPieces
import R5TranslateCombinedClockValues
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TranslateLow
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB R5TranslateVerified
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse Truth
open R5AdmissibleModel R5AdmissibleSemantics
open R5UpperTruth (Frame MemAt EqualTruth Both memAt_iff)
open R5TranslatePool (Diagram AtomRule Maps)
open R5TranslateRows (Decoder succ)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)}
    {F : Frame L} {G : L.M} {J : F.Context G}
    {A : AtomRule (inL V)} {Q : Diagram R A} {Y : Obj V}
    {p q x y d w n : N L} {f g v : Obj V} {σ : Env L}
variable {s : Bool} {b i e : N L}
open GapStudy.ThreeSort (Low Full)
open R5UpperChecker (put emit)
local notation "World" => GapStudy.ThreeSort.Env
variable {ρ : World F.B.model} {j : ℕ} {u z : Obj V}
open R5TranslateCombined.Eval (ClockFixed ClockAt ClockValues)
local instance terminalM : Nonempty L.M := ⟨L.numObj⟩

/-- 原时钟域由给定的实际槽指定。过去和配对用同一组三类参数。 -/
theorem clock_fixed (D : Decoder R Q.d Y Q.I) (T : Tags J Q) (r : ClockAtoms J Q)
    (sub : Sub (inL V) J.v v) (h : Reading F Q (e₀ R b) (ax R b) n σ v f)
    (p : Reading F Q (e₀ R b) (pre R) n σ v g) (truth : Graph.Entry (inL V) F.t g v)
    {I : F.B.model.F} (slot : Graph.Entry (inL V) v (σ false (dest R 2 (e₀ R b) R.zero)) I.val.val) :
    ∃ E, GapStudy.RealClock.Clock F.B.ground I E ∧ ClockFixed F Q b n σ v I E := by
  obtain ⟨ρ,a⟩ := start_world h.call h.bound h.row sub h.length
  obtain ⟨l,m,c⟩ := (pre_read D T r a.arrow.1 p.image).mp truth
  have eq : I=ρ.f 0 := Subtype.ext (Subtype.ext (h.length.single slot a.arrow.1.first_family))
  subst I
  refine ⟨ρ.f 1,c,?_⟩
  intro W u mu au i _ w mw aw H prior y my ay
  have st := (a.arrow.2.top (W:=W) mu au).real (t:=i) mw aw
  have hist := st.arrow.2.top (W:=H) my ay
  constructor
  · intro c rc
    exact (past_read D T r.2.2 l m (W:=W) (t:=i) (H:=H) hist.conjunction.1 rc.image).mpr prior
  intro x z az g rg
  have bit := hist.conjunction.2.real (t:=x) rg.row az
  exact pair_read_at D T r.2.2 l m (W:=W) (t:=i) (H:=H) (X:=x) bit.conjunction.1.arrow.1 rg.image
end
end R5TranslateLow
