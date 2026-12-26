import R5TranslateCombinedDirect
import R5TranslateLowView

/-! 两类概括共用一个逐值接口。见证和查询均在实际赋值确定后选取。 -/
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
open GapStudy.ThreeSort (Kind)

abbrev kind := GapStudy.ThreeSort.Tagged.KindIndex

def CaTruth (F : R5UpperTruth.Frame L) (j : ℕ) (v g : Obj V) :=
  ∃ W, Mem (inL V) W F.c ∧ Mem (inL V) W (domain F (j+1)) ∧
    ∀ u, Mem (inL V) u F.d → Val.Append (inL V) v W u → ∀ x, Mem (inL V) x (domain F j) →
    Mem (inL V) x F.c → ∀ z, Mem (inL V) z F.d → Val.Append (inL V) u x z →
      (Mem (inL V) x W ↔ Graph.Entry (inL V) F.t g z)

def CaRead (F : R5UpperTruth.Frame L) (Q : Diagram R A) (k : Kind) (b n : N L) (σ : Env L)
    (z g : Obj V) :=
  let p := moved R false R.zero b
  let d := R.S (dep R p)
  Reading F Q (R5TranslateLow.bind R (kind k) (init R d) (R.S d)) p (R.S (R.S n))
    (push (push σ false R.zero n.val) false (R.S d) (R.S n).val) z g

/-- 一次选取低型公式及参数，只比较随后真正测试的赋值。 -/
def CaValues (F : R5UpperTruth.Frame L) (Q : Diagram R A) (k : Kind) (b n : N L) (σ : Env L)
    (v g : Obj V) :=
  ∃ P q, F.Low q P ∧ ∃ (H : L.M) (i : F.B.model.R),
    ∀ W, Mem (inL V) W (domain F (kind k+1)) → ∀ u, Mem (inL V) u F.d → Val.Append (inL V) v W u →
    ∀ x, Mem (inL V) x (domain F (kind k)) → ∀ z, Val.Append (inL V) u x z →
      CaRead F Q k b n σ z g → (F.eval q P H.val i.val.val x ↔ Graph.Entry (inL V) F.t g z)

theorem ca_collect {k : Kind} (h : CA R k b p)
    (i : Q.I (code R (R5TranslateLow.bind R (kind k) (init R (R.S (dep R (moved R false R.zero b))))
      (fresh R (moved R false R.zero b))) (moved R false R.zero b)) (R.S (R.S n)).val
      (push (push σ false R.zero n.val) false (fresh R (moved R false R.zero b)) (R.S n).val) g)
    (t : TypedAt R F σ v n.val (R.S (dep R (moved R false R.zero b))) (width R (moved R false R.zero b)))
    (u : CaValues F Q k b n σ v g) : CaTruth F (kind k) v g := by
  obtain ⟨P,q,l,H,j,eq⟩ := u
  obtain ⟨⟨Y,ny⟩,⟨Z,rz⟩⟩ := F.comprehend l H j
  have get : ∃ W, Mem (inL V) W F.c ∧ Mem (inL V) W (domain F (kind k+1)) ∧
      ∀ x, Mem (inL V) x (domain F (kind k)) → (Mem (inL V) x W ↔ F.eval q P H.val j.val.val x) := by
    cases k
    · refine ⟨_,F.inside Y.val,(F.real_iff _).mpr ⟨Y,rfl⟩,?_⟩
      intro x hx
      obtain ⟨X,rfl⟩ := (F.num_iff _).mp hx
      exact ny X
    refine ⟨_,F.inside Z.val,(F.fam_iff _).mpr ⟨Z,rfl⟩,?_⟩
    intro x hx
    obtain ⟨X,rfl⟩ := (F.real_iff _).mp hx
    exact rz X
  obtain ⟨W,mw,tw,read⟩ := get
  refine ⟨W,mw,tw,?_⟩
  intro a ma aa x hx _ z mz az
  exact (read x hx).trans (eq W tw a ma aa x hx z az
    ((ca_matrix (Q:=Q) (F:=F) (n:=n) (σ:=σ) (v:=v) h).2 g i t a W x z ma aa hx mz az))

def CaAt (K : F.Context G) (Q : Diagram R A) (k : Kind) (b n : N L) (σ : Env L) :=
  let p := moved R false R.zero b
  let d := R.S (dep R p)
  let t := R5TranslateLow.bind R (kind k) (init R d) (R.S d)
  let τ := push (push σ false R.zero n.val) false (R.S d) (R.S n).val
  View R false b R.zero b → ∀ a g, Q.I (ga R d (width R p)) n.val σ a →
    Q.I (code R t p) (R.S (R.S n)).val τ g → ∀ v, Mem (inL V) v F.d → Sub (inL V) K.v v →
      Graph.Entry (inL V) F.t a v → TypedAt R F σ v n.val d (width R p) →
        CaTruth F (kind k) v g ∨ CaValues F Q k b n σ v g

variable (D : Decoder R Q.d Y Q.I) (T : Tags K Q)
include D T in
theorem ca_at {k : Kind} (h : CA R k b p) (i : Q.I p n.val σ f)
    (u : CaAt K Q k b n σ) : TrueLine (inL V) F.c F.d F.t K.v n.val f := by
  let j := GapStudy.ThreeSort.Tagged.KindIndex k
  have hj : j≤1 := by cases k <;> decide
  have r := i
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
  have request := u (ca_matrix (Q:=Q) (F:=F) (σ:=σ) (v:=v) (n:=n) h).1 a g ia ig v mv sub truth ok
  obtain ⟨W,mw,wy,ans⟩ := request.elim id (ca_collect h ig ok)
  obtain ⟨w,ew,aw⟩ := F.row.1.2.2 _ mv _ mw
  have lw := kp_push_length H F.row ew lv (succ R n) aw
  have sw : Sub (inL V) K.v w := fun _ r => app_sub aw _ (sub _ r)
  have we : Graph.Entry (inL V) w n.val W := (aw.kp_entry H lv).mpr (.inr ⟨rfl,rfl⟩)
  apply (node_iff H F.row ec (D.well ic) mv fit).mpr
  refine (show SomeValue (inL V) F.c F.d F.t e v from ⟨W,w,mw,ew,aw,?_⟩)
  apply (node_iff H F.row et (D.well ie) ew ((fits_iff F.row ew).mpr lw)).mpr
  refine (conj_iff pair).mpr ⟨(memAt_iff H F.row tag ew lw we
    (sw.move (domain_entry K (j+1) (by omega)))).2.mpr wy,(al _ ew sw lw).mpr ?_⟩
  intro x mx hx z mz az
  have lz := kp_push_length H F.row mz lw (succ R _) az
  have xe : Graph.Entry (inL V) z (R.S n).val x := (az.kp_entry H lw).mpr (.inr ⟨rfl,rfl⟩)
  exact (R5UpperTruth.eq_iff H F.row eq mz lz (D.well mb) (D.well ig)).mpr
    ((memAt_iff H F.row bel mz lz xe ((app_sub az).move we)).2.trans (ans w ew aw x hx mx z mz az))
end
end R5TranslateCombined.Eval
