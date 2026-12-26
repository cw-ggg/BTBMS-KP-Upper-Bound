import R5TranslateCombinedGate

/-! 同一时钟行的固定片段、低型查询与真值。域测试由实际环境计算。 -/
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
open GapStudy.RealClock (Restricts)
local instance clockM : Nonempty L.M := ⟨L.numObj⟩

/-- 递归仅在域内和实际截断处读取矩阵。 -/
def ClockValues (F : R5UpperTruth.Frame L) (Q : Diagram R A) (b n : N L) (σ : Env L)
    (v : Obj V) (I E : F.B.model.F) :=
  ∃ P q, F.Low q P ∧
    ∀ (W : F.B.model.F) u, Mem (inL V) u F.d → Val.Append (inL V) v W.val.val u →
    ∀ (i : F.B.model.R), F.B.model.upper i I → ∀ w, Mem (inL V) w F.d → Val.Append (inL V) u i.val.val w →
    ∀ H, Restricts F.B.ground I E W i H → ∀ y, Mem (inL V) y F.d → Val.Append (inL V) w H.val.val y →
    ∀ (x : F.B.model.R) z, Val.Append (inL V) y x.val.val z → ∀ g,
      Reading F Q (e₄ R b) b (R.S (R.S (R.S (R.S n)))) (τ₄ R b n σ) z g →
        (F.eval q P H.val.val i.val.val x.val.val ↔ Graph.Entry (inL V) F.t g z)

/-- 固定片段只负责把实际截断和配对译成真值。 -/
def ClockFixed (F : R5UpperTruth.Frame L) (Q : Diagram R A) (b n : N L) (σ : Env L)
    (v : Obj V) (I E : F.B.model.F) :=
  ∀ (W : F.B.model.F) u, Mem (inL V) u F.d → Val.Append (inL V) v W.val.val u →
  ∀ (i : F.B.model.R), F.B.model.upper i I → ∀ w, Mem (inL V) w F.d → Val.Append (inL V) u i.val.val w →
  ∀ H, Restricts F.B.ground I E W i H → ∀ y, Mem (inL V) y F.d → Val.Append (inL V) w H.val.val y →
    (∀ c, Reading F Q (e₃ R b) (past R) (R.S (R.S (R.S n))) (τ₃ R b n σ) y c →
      Graph.Entry (inL V) F.t c y) ∧
    ∀ (x : F.B.model.R) z, Val.Append (inL V) y x.val.val z → ∀ g,
      Reading F Q (e₄ R b) (pair R) (R.S (R.S (R.S (R.S n)))) (τ₄ R b n σ) z g →
        (Graph.Entry (inL V) F.t g z ↔ F.B.ground.edge W i x)

/-- 在实际前提真时，才要求时钟和求值信息。 -/
def ClockAt (K : F.Context G) (Q : Diagram R A) (x n : N L) (σ : Env L) :=
  let b := moved R true R.zero x
  View R true x R.zero x → Spine R b → ∀ v, Sub (inL V) K.v v →
    TypedAt R F σ v n.val (dep R (ax R b)) (width R (ax R b)) →
    ∀ f, Reading F Q (e₀ R b) (ax R b) n σ v f →
    ∀ a, Reading F Q (e₀ R b) (pre R) n σ v a → Graph.Entry (inL V) F.t a v →
    ∀ I : F.B.model.F, Graph.Entry (inL V) v (σ false (dest R 2 (e₀ R b) R.zero)) I.val.val →
      ∃ E, GapStudy.RealClock.Clock F.B.ground I E ∧ ClockFixed F Q b n σ v I E ∧ ClockValues F Q b n σ v I E

variable (D : Decoder R Q.d Y Q.I) (T : Tags K Q)
include D T

theorem clock_solve (h : Reading F Q (e₀ R b) (ax R b) n σ v f)
    (sub : Sub (inL V) K.v v) {I E : F.B.model.F}
    (r : Graph.Entry (inL V) v (σ false (dest R 2 (e₀ R b) R.zero)) I.val.val)
    (clock : GapStudy.RealClock.Clock F.B.ground I E) (fixed : ClockFixed F Q b n σ v I E)
    (value : ClockValues F Q b n σ v I E)
    (s : Reading F Q (e₀ R b) (someF R (rows R b)) n σ v g) : Graph.Entry (inL V) F.t g v := by
  obtain ⟨P,q,l,transfer⟩ := value
  obtain ⟨W,_,answers⟩ := F.recursion l I E clock
  apply read_some D T s sub W
  intro u mu au _ ru
  have su : Sub (inL V) K.v u := fun _ t => app_sub au _ (sub _ t)
  apply read_all D T ru su
  intro i w mw aw _ rw
  obtain ⟨_,_,gateR,body,e⟩ := read_imp D rw
  apply e.mpr
  intro pass
  have hi := (gate_iff T h (I:=I) (W:=W) (i:=i) r mu au aw gateR).mp pass
  obtain ⟨H,prior,ans⟩ := answers i hi
  have sw : Sub (inL V) K.v w := fun _ t => app_sub aw _ (su _ t)
  apply read_some D T body sw H
  intro y my ay _ history
  obtain ⟨c,_,rc,all,conj⟩ := history.conjunction D
  obtain ⟨cut,digit⟩ := fixed W u mu au i hi w mw aw H prior y my ay
  have sy : Sub (inL V) K.v y := fun _ t => app_sub ay _ (sw _ t)
  refine conj.mpr ⟨cut c rc,read_all D T all sy ?_⟩
  intro x z _ az _ line
  obtain ⟨a,m,ra,rm,eq⟩ := read_both D line
  exact eq.mpr ((digit x z az a ra).trans ((ans x).trans
    (transfer W u mu au i hi w mw aw H prior y my ay x z az m rm)))

theorem clock_at (h : Clock R b p) (i : Q.I p n.val σ f)
    (u : ClockAt K Q b n σ) : TrueLine (inL V) F.c F.d F.t K.v n.val f := by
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
  obtain ⟨E,clock,fixed,value⟩ := u view sp v sub ty g root a preR ok I r
  exact clock_solve D T root sub (I:=I) r clock fixed value s
end
end R5TranslateCombined.Eval
