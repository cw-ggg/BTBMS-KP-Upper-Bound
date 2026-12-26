import R5TranslateCombinedRun

/-! 分离固定段和矩阵。由原图重建四个固定段的真实读值。 -/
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
local instance piecesM : Nonempty L.M := ⟨L.numObj⟩

def FixedAt (F : R5UpperTruth.Frame L) (Q : Diagram R A) (b n : N L) (σ : Env L) (v : Obj V) :=
  ∀ a, Reading F Q (e₀ R b) (pre R) n σ v a → Graph.Entry (inL V) F.t a v →
  ∀ I : F.B.model.F, Graph.Entry (inL V) v (σ false (dest R 2 (e₀ R b) R.zero)) I.val.val →
    ∃ E, GapStudy.RealClock.Clock F.B.ground I E ∧ ClockFixed F Q b n σ v I E

variable (D : Decoder R Q.d Y Q.I) (T : Tags K Q)
include D T

private theorem family_child (h : Reading F Q e (someF R p) n σ v f) (sub : Sub (inL V) K.v v)
    (W : F.B.model.F) {z : Obj V} (mz : Mem (inL V) z F.d) (az : Val.Append (inL V) v W.val.val z) :
    ∃ g, Reading F Q (R5TranslateLow.bind R 2 e (fresh R (neg R p))) p (R.S n)
        (push σ false (fresh R (neg R p)) n.val) z g := by
  obtain ⟨_,r,_⟩ := h.negative D
  obtain ⟨_,i,_⟩ := r.quantifier D T sub (q:=neg R p) (j:=2)
    (.inr (.inr ⟨rfl,_,R5TranslateEnd.S_ne R R.zero,rfl⟩))
  obtain ⟨g,k,_⟩ := (i _ ((F.fam_iff _).mpr ⟨W,rfl⟩) z mz az).negative D
  exact ⟨g,k⟩

private theorem real_child (h : Reading F Q e (allF R 1 p) n σ v f) (sub : Sub (inL V) K.v v)
    (i : F.B.model.R) {z : Obj V} (mz : Mem (inL V) z F.d) (az : Val.Append (inL V) v i.val.val z) :
    ∃ g, Reading F Q (R5TranslateLow.bind R 1 e (fresh R p)) p (R.S n)
        (push σ false (fresh R p) n.val) z g := by
  obtain ⟨g,k,_⟩ := h.quantifier D T sub (q:=p) (j:=1) (.inr (.inl ⟨rfl,rfl⟩))
  exact ⟨g,k _ ((F.real_iff _).mpr ⟨i,rfl⟩) z mz az⟩

theorem clock_pieces (h : Reading F Q (e₀ R b) (ax R b) n σ v f) (sub : Sub (inL V) K.v v)
    (fixed : FixedAt F Q b n σ v) {a t c m : Obj V}
    (ia : Q.I (code R (e₀ R b) (pre R)) n.val σ a)
    (it : Q.I (code R (e₂ R b) (gate R)) (R.S (R.S n)).val (τ₂ R b n σ) t)
    (ic : Q.I (code R (e₃ R b) (past R)) (R.S (R.S (R.S n))).val (τ₃ R b n σ) c)
    (im : Q.I (code R (e₄ R b) (pair R)) (R.S (R.S (R.S (R.S n)))).val (τ₄ R b n σ) m) :
    ClockPieces F v a t c m := by
  obtain ⟨_,_,ra,s,_⟩ := read_imp D h
  obtain rfl := D.single ia ra.image
  intro ok
  obtain ⟨I,ri⟩ := (gate_slots h).1
  obtain ⟨E,clock,rest⟩ := fixed _ ra ok I ri
  refine ⟨I,E,clock,?_⟩
  intro W u mu au i w mw aw pass
  obtain ⟨_,rows⟩ := family_child D T s sub W mu au
  have su : Sub (inL V) K.v u := fun _ t => app_sub au _ (sub _ t)
  obtain ⟨_,stage⟩ := real_child D T rows su i mw aw
  obtain ⟨_,_,rt,body,_⟩ := read_imp D stage
  obtain rfl := D.single it rt.image
  have hi := (gate_iff T h (I:=I) (W:=W) (i:=i) ri mu au aw rt).mp pass
  refine ⟨hi,?_⟩
  intro H prior y my ay
  have sw : Sub (inL V) K.v w := fun _ t => app_sub aw _ (su _ t)
  obtain ⟨_,history⟩ := family_child D T body sw H my ay
  obtain ⟨_,_,rc,all,_⟩ := history.conjunction D
  obtain rfl := D.single ic rc.image
  obtain ⟨cut,digit⟩ := rest W u mu au i hi w mw aw H prior y my ay
  refine ⟨cut _ rc,?_⟩
  intro x z mz az
  have sy : Sub (inL V) K.v y := fun _ t => app_sub ay _ (sw _ t)
  obtain ⟨_,line⟩ := real_child D T all sy x mz az
  obtain ⟨_,_,rm,_,_⟩ := read_both D line
  obtain rfl := D.single im rm.image
  exact digit x z az _ rm
end
end R5TranslateCombined.Eval
