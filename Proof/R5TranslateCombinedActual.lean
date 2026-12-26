import R5TranslateCombinedValues
import R5TranslateCombinedPieces

/-! 两种概括和时钟可由独立的方法供给。仅需处理未被概括覆盖的时钟。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5TranslateCombined.Eval
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse Truth
open R5AdmissibleModel R5AdmissibleSemantics R5TranslateLow
open R5TranslateRows (Decoder succ)
open R5TranslateVerified (dep Con Rel ga)
open R5TranslatePool (Diagram AtomRule)
open R5UpperTruth (memAt_iff)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)}
    {F : R5UpperTruth.Frame L} {G : L.M} {K : F.Context G}
    {A : AtomRule (inL V)} {Q : Diagram R A} {Y : Obj V}
    {p q e b n : N L} {f g v : Obj V} {σ : Env L}
local instance actualM : Nonempty L.M := ⟨L.numObj⟩

def RunAt (K : F.Context G) (Q : Diagram R A) (x n : N L) (σ : Env L) :=
  let b := moved R true R.zero x
  View R true x R.zero x → Spine R b → ∀ v, Sub (inL V) K.v v →
    TypedAt R F σ v n.val (dep R (ax R b)) (width R (ax R b)) →
    ∀ f, Reading F Q (e₀ R b) (ax R b) n σ v f →
    ∀ a, Reading F Q (e₀ R b) (pre R) n σ v a → Graph.Entry (inL V) F.t a v →
    ∀ I : F.B.model.F, Graph.Entry (inL V) v (σ false (dest R 2 (e₀ R b) R.zero)) I.val.val →
    ∀ g, Q.I (code R (e₄ R b) b) (R.S (R.S (R.S (R.S n)))).val (τ₄ R b n σ) g →
      ∃ E, ClockFixed F Q b n σ v I E ∧ ClockRun F Q b n σ v I E g

theorem run_at_of_values (u : ClockAt K Q b n σ) : RunAt K Q b n σ := by
  intro m sp v sub ty f h a r ok I i g _
  obtain ⟨E,c,fixed,t⟩ := u m sp v sub ty f h a r ok I i
  exact ⟨E,fixed,run_of_values c t⟩

variable (D : Decoder R Q.d Y Q.I) (T : Tags K Q)
include D T in
theorem clock_run (h : Clock R b p) (i : Q.I p n.val σ f)
    (u : RunAt K Q b n σ) : TrueLine (inL V) F.c F.d F.t K.v n.val f := by
  have c := h.2.1
  rw [h.2.2.2.1,ax_eq] at i
  rw [ax_eq] at c
  obtain ⟨_,g,ia,ig,im⟩ := D.imp i
  intro v mv sub fit
  apply (imp_iff L.H.innerCore F.row im (D.well ia) (D.well ig) mv fit).mpr
  intro guard
  have ty := typed D T c ia guard mv sub ((fits_iff F.row mv).mp fit)
  obtain ⟨view,sp,start⟩ := clock_start (F:=F) (Q:=Q) (n:=n) (σ:=σ) (v:=v) (f:=g) h
  have root := start ig mv ty
  obtain ⟨a,_,preR,s,e⟩ := read_imp D root
  apply e.mpr
  intro ok
  obtain ⟨I,r⟩ := (gate_slots root).1
  obtain ⟨m,im⟩ := clock_image D T sp root.image
  obtain ⟨E,fixed,run⟩ := u view sp v sub ty g root a preR ok I r m im
  exact solve_run D T root sub (I:=I) r fixed im run s

open R5TranslatePool (entries)
open R5TranslateProgram (DiagramFor)
open R5TranslateRec (matrixCode)
open R5TranslateEval (P)
open R5AdmissibleDomain (PerSeed)
variable {h d i : N L} {r t S c : Obj V} {flag : Bool} {W : DiagramFor K R (entries L r) h d}

theorem Setup.direct_run (a : Setup K R P h b r flag d W t S c)
    (ca : ∀ i n σ g, Pending K W i n σ g → ∀ k, CA R k (matrixCode R (slot R h i)) (stmt R h i) →
      TrueLine (inL V) F.c F.d F.t K.v n.val g)
    (clock : ∀ i n σ g, Pending K W i n σ g →
      (∀ k, ¬CA R k (matrixCode R (slot R h i)) (stmt R h i)) →
      Clock R (matrixCode R (slot R h i)) (stmt R h i) →
      RunAt K W (matrixCode R (slot R h i)) n σ) : Direct K W := by
  intro i n σ g v
  by_cases u : ∃ k, CA R k (matrixCode R (slot R h i)) (stmt R h i)
  · obtain ⟨k,z⟩ := u
    exact ca i n σ g v k z
  have no := fun k z => u ⟨k,z⟩
  have row := (v.low.resolve_left (no .num)).resolve_left (no .real)
  exact clock_run a.placed.view.decode (R5TranslateLow.tags a.agreed _ W) row v.image.2
    (clock i n σ g v no row)
end
end R5TranslateCombined.Eval
