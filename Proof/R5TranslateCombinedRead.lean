import R5TranslateCombinedDirect
import R5TranslateLowView

/-! 由同一实际读值沿时钟外壳逐层下降。 -/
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

variable (D : Decoder R Q.d Y Q.I) (T : Tags K Q)
include D in
theorem read_imp (h : Reading F Q e (imp R p q) n σ v f) :
    ∃ a b, Reading F Q e p n σ v a ∧ Reading F Q e q n σ v b ∧
      (Graph.Entry (inL V) F.t f v ↔ (Graph.Entry (inL V) F.t a v → Graph.Entry (inL V) F.t b v)) := by
  obtain ⟨_,r,u⟩ := h.negative D
  obtain ⟨a,_,i,j,w⟩ := r.conjunction D
  obtain ⟨b,k,t⟩ := j.negative D
  exact ⟨a,b,i,k,by rw [u,w,t]; tauto⟩

include D in
theorem read_both (h : Reading F Q e (both R p q) n σ v f) :
    ∃ a b, Reading F Q e p n σ v a ∧ Reading F Q e q n σ v b ∧
      (Graph.Entry (inL V) F.t f v ↔ (Graph.Entry (inL V) F.t a v ↔ Graph.Entry (inL V) F.t b v)) := by
  obtain ⟨_,_,r,s,u⟩ := h.conjunction D
  obtain ⟨a,b,i,j,w⟩ := read_imp D r
  obtain ⟨_,_,k,l,t⟩ := read_imp D s
  obtain rfl := D.single i.image l.image
  obtain rfl := D.single j.image k.image
  exact ⟨_,_,i,j,by rw [u,w,t]; tauto⟩

local instance hasM : Nonempty L.M := ⟨L.numObj⟩
include D T in
theorem read_all (h : Reading F Q e (allF R 1 p) n σ v f) (sub : Sub (inL V) K.v v)
    (step : ∀ (i : F.B.model.R) z, Mem (inL V) z F.d → Val.Append (inL V) v i.val.val z →
      ∀ g, Reading F Q (R5TranslateLow.bind R 1 e (fresh R p)) p (R.S n)
        (push σ false (fresh R p) n.val) z g → Graph.Entry (inL V) F.t g z) :
    Graph.Entry (inL V) F.t f v := by
  obtain ⟨g,i,a⟩ := h.quantifier D T sub (q:=p) (j:=1) (.inr (.inl ⟨rfl,rfl⟩))
  apply a.mpr
  intro y _ hy z mz az
  obtain ⟨x,rfl⟩ := (F.real_iff _).mp hy
  exact step x z mz az g (i _ hy z mz az)

include D T in
theorem read_some (h : Reading F Q e (someF R p) n σ v f) (sub : Sub (inL V) K.v v)
    (W : F.B.model.F)
    (step : ∀ z, Mem (inL V) z F.d → Val.Append (inL V) v W.val.val z → ∀ g,
      Reading F Q (R5TranslateLow.bind R 2 e (fresh R (neg R p))) p (R.S n)
        (push σ false (fresh R (neg R p)) n.val) z g → Graph.Entry (inL V) F.t g z) :
    Graph.Entry (inL V) F.t f v := by
  obtain ⟨_,r,u⟩ := h.negative D
  have ne : num R 1 ≠ R.zero := fun t => (by decide : (1:ℕ)≠0)
    (R5TranslateEnd.digits R (show num R 1 = num R 0 from t))
  obtain ⟨_,i,a⟩ := r.quantifier D T sub (q:=neg R p) (j:=2) (.inr (.inr ⟨rfl,_,ne,rfl⟩))
  obtain ⟨z,mz,az⟩ := F.row.1.2.2 _ h.row _ (F.inside W.val)
  have mw := (F.fam_iff _).mpr ⟨W,rfl⟩
  obtain ⟨g,k,t⟩ := (i _ mw z mz az).negative D
  exact u.mpr fun w => t.mp (a.mp w _ (F.inside W.val) mw z mz az) (step z mz az g k)
end
end R5TranslateCombined.Eval
