import R5TranslateCombinedClockValues

/-! 提前取出实际矩阵的唯一译本。递归的解可由任意方法供给。 -/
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
local instance runM : Nonempty L.M := ⟨L.numObj⟩

def ClockRun (F : R5UpperTruth.Frame L) (Q : Diagram R A) (b n : N L) (σ : Env L)
    (v : Obj V) (I E : F.B.model.F) (g : Obj V) :=
  ∃ W : F.B.model.F, ∀ i, F.B.model.upper i I → ∃ H, Restricts F.B.ground I E W i H ∧
    ∀ (x : F.B.model.R) u w y z, Mem (inL V) u F.d → Val.Append (inL V) v W.val.val u →
      Mem (inL V) w F.d → Val.Append (inL V) u i.val.val w →
      Mem (inL V) y F.d → Val.Append (inL V) w H.val.val y →
      Mem (inL V) z F.d → Val.Append (inL V) y x.val.val z →
      Reading F Q (e₄ R b) b (R.S (R.S (R.S (R.S n)))) (τ₄ R b n σ) z g →
        (F.B.ground.edge W i x ↔ Graph.Entry (inL V) F.t g z)

theorem run_of_values {I E : F.B.model.F} (clock : GapStudy.RealClock.Clock F.B.ground I E)
    (u : ClockValues F Q b n σ v I E) : ClockRun F Q b n σ v I E g := by
  obtain ⟨P,q,l,transfer⟩ := u
  obtain ⟨W,_,answers⟩ := F.recursion l I E clock
  refine ⟨W,?_⟩
  intro i hi
  obtain ⟨H,prior,ans⟩ := answers i hi
  refine ⟨H,prior,?_⟩
  intro x a w y z ma aa mw aw my ay _ az read
  exact (ans x).trans (transfer W a ma aa i hi w mw aw H prior y my ay x z az g read)

variable (D : Decoder R Q.d Y Q.I) (T : Tags K Q)
include D T

theorem clock_image (sp : Spine R b) (i : Q.I (code R (e₀ R b) (ax R b)) n.val σ f) :
    ∃ g, Q.I (code R (e₄ R b) b) (R.S (R.S (R.S (R.S n)))).val (τ₄ R b n σ) g := by
  rw [sp.equation] at i
  obtain ⟨_,_,_,r,_⟩ := D.imp i
  obtain ⟨_,j,_⟩ := ex_read D T (k:=2) le_rfl r
  obtain ⟨_,s,_⟩ := all_read D T (k:=1) (by decide) j
  obtain ⟨_,_,_,ih,_⟩ := D.imp s
  obtain ⟨_,h,_⟩ := ex_read D T (k:=2) le_rfl ih
  obtain ⟨_,_,_,_,_,_,iu⟩ := D.and h
  obtain ⟨_,iz,_⟩ := all_read D T (k:=1) (by decide) iu
  obtain ⟨_,_,_,iq,_⟩ := pair_read D iz
  exact ⟨_,iq⟩

theorem solve_run (h : Reading F Q (e₀ R b) (ax R b) n σ v f)
    (sub : Sub (inL V) K.v v) {I E : F.B.model.F} {m : Obj V}
    (r : Graph.Entry (inL V) v (σ false (dest R 2 (e₀ R b) R.zero)) I.val.val)
    (fixed : ClockFixed F Q b n σ v I E)
    (matrix : Q.I (code R (e₄ R b) b) (R.S (R.S (R.S (R.S n)))).val (τ₄ R b n σ) m)
    (run : ClockRun F Q b n σ v I E m)
    (s : Reading F Q (e₀ R b) (someF R (rows R b)) n σ v g) : Graph.Entry (inL V) F.t g v := by
  obtain ⟨W,answers⟩ := run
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
  intro x z mz az _ line
  obtain ⟨a,m₂,ra,rm,eq⟩ := read_both D line
  obtain rfl := D.single matrix rm.image
  exact eq.mpr ((digit x z az a ra).trans (ans x u w y z mu au mw aw my ay mz az rm))
end
end R5TranslateCombined.Eval
