import R5TranslateLowRead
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
open GapStudy.ThreeSort (Kind)

/-- 矩阵以外的概括外壳，由实际图解出，不要求直接等于 Collects。 -/
def CaData (J : F.Context G) (Q : Diagram R A) (k : Kind) (b n : N L) (σ : Env L) :=
  let p := moved R false R.zero b
  let d := R.S (dep R p)
  let x := R.S d
  let t := bind R (GapStudy.ThreeSort.Tagged.KindIndex k) (init R d) x
  let τ := push (push σ false R.zero n.val) false x (R.S n).val
  ∀ g, Q.I (code R t p) (R.S (R.S n)).val τ g →
    ∀ v, Mem (inL V) v F.d → Sub (inL V) J.v v → TypedAt R F σ v n.val d (width R p) →
      CAQuery F v (R.S n).val (R.S (R.S n)).val g

variable (D : Decoder R Q.d Y Q.I) (T : Tags J Q)
include D T in
theorem ca_true {b : N L} {k : Kind} (h : CA R k b p) (i : I J Q p n.val σ f)
    (u : CaData J Q k b n σ) : TrueLine (inL V) F.c F.d F.t J.v n.val f := by
  let j := GapStudy.ThreeSort.Tagged.KindIndex k
  have hj : j≤1 := by cases k <;> decide
  have r := i.2
  rw [h.2.2.2.2] at r
  obtain ⟨a,c,ia,ic,im⟩ := D.imp r
  obtain ⟨e,ec,ie⟩ := D.bind false ic
  obtain ⟨o,t,s,et,pair,it,is⟩ := D.and ie
  obtain ⟨z,iz,al⟩ := all_read D T (k:=j) (by omega) is
  obtain ⟨m,g,mb,ig,eq⟩ := pair_read D iz
  have tag := T.tag (j+1) (by omega) it
  have bel := T.bel (3+j) (by omega) mb
  have ne : R.zero ≠ R.S (R.S (dep R (moved R false R.zero b))) := by
    rw [R.z,R.s]; exact ((R.M.zero _).trans_lt (R.M.lt_next _)).ne
  simp only [push,and_self,↓reduceIte] at tag
  simp only [push,and_self,↓reduceIte,true_and,ne] at bel
  intro v mv sub fit
  let H := L.H.innerCore
  have lv := (fits_iff F.row mv).mp fit
  apply (imp_iff H F.row im (D.well ia) (D.well ic) mv fit).mpr
  intro truth
  have ok := typed D T h.2.1 ia truth mv sub lv
  obtain ⟨W,mw,wy,ans⟩ := collect hj (u g ig v mv sub ok) lv (succ R n) (succ R _)
  obtain ⟨w,ew,aw⟩ := F.row.1.2.2 _ mv _ mw
  have lw := kp_push_length H F.row ew lv (succ R n) aw
  have sw : Sub (inL V) J.v w := fun _ r => app_sub aw _ (sub _ r)
  have we : Graph.Entry (inL V) w n.val W := (aw.kp_entry H lv).mpr (.inr ⟨rfl,rfl⟩)
  apply (node_iff H F.row ec (D.well ic) mv fit).mpr
  refine (show SomeValue (inL V) F.c F.d F.t e v from ⟨W,w,mw,ew,aw,?_⟩)
  apply (node_iff H F.row et (D.well ie) ew ((fits_iff F.row ew).mpr lw)).mpr
  refine (conj_iff pair).mpr ⟨(memAt_iff H F.row tag ew lw we
    (sw.move (domain_entry J (j+1) (by omega)))).2.mpr wy,(al _ ew sw lw).mpr ?_⟩
  intro x mx hx z mz az
  have lz := kp_push_length H F.row mz lw (succ R _) az
  have xe : Graph.Entry (inL V) z (R.S n).val x := (az.kp_entry H lw).mpr (.inr ⟨rfl,rfl⟩)
  exact (R5UpperTruth.eq_iff H F.row eq mz lz (D.well mb) (D.well ig)).mpr
    ((memAt_iff H F.row bel mz lz xe ((app_sub az).move we)).2.trans (ans w ew aw x hx mx z mz az))
end
end R5TranslateLow
