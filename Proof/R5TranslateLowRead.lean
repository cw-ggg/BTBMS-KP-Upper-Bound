import R5TranslateLowQuery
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

variable (D : Decoder R Q.d Y Q.I) (T : Tags J Q)
include D T in
theorem all_read {k : ℕ} (hk : k≤2) (i : Q.I (allAt R k x p) n.val σ f) :
    ∃g, Q.I p (R.S n).val (push σ false x n.val) g ∧
      ∀ v, Mem (inL V) v F.d → Sub (inL V) J.v v → Graph.OnDomain (inL V) v n.val →
        (Graph.Entry (inL V) F.t f v ↔ ∀ y, Mem (inL V) y F.c → Mem (inL V) y (domain F k) →
          ∀ z, Mem (inL V) z F.d → Val.Append (inL V) v y z → Graph.Entry (inL V) F.t g z) := by
  obtain ⟨u,b,r,t,h,l,s,c⟩ := D.gen false i
  obtain ⟨a,g,ta,ig,im⟩ := D.imp b
  have tag := T.tag k hk ta
  simp only [push,and_self,↓reduceIte] at tag
  refine ⟨g,ig,?_⟩
  intro v mv sub lv
  let H := L.H.innerCore
  have fit := (fits_iff F.row mv).mpr lv
  have ev {y z} (mz : Mem (inL V) z F.d) (az : Val.Append (inL V) v y z) :
      Graph.Entry (inL V) F.t u z ↔ (Mem (inL V) y (domain F k) → Graph.Entry (inL V) F.t g z) := by
    have lz := kp_push_length H F.row mz lv s az
    have ey : Graph.Entry (inL V) z n.val y := (az.kp_entry H lv).mpr (.inr ⟨rfl,rfl⟩)
    rw [imp_iff H F.row im (D.well ta) (D.well ig) mz ((fits_iff F.row mz).mpr lz),
      (memAt_iff H F.row tag mz lz ey ((app_sub az).move (sub.move (domain_entry J k hk)))).2]
  constructor
  · intro e y my hy z mz az
    have gen : R5TruthLogic.All (inL V) n.val (R.S n).val none f u := ⟨r,t,h,⟨s,t,l,rfl⟩,c⟩
    exact (ev mz az).mp (gen.use H F.row (D.well b) mv lv my mz az trivial e) hy
  intro e
  apply (node_iff H F.row h (D.well i) mv fit).mpr
  intro er
  obtain ⟨y,z,my,mz,az,et⟩ := (show SomeValue (inL V) F.c F.d F.t t v from at_node H F.row l er)
  exact (show ¬Graph.Entry (inL V) F.t u z from at_node H F.row c et)
    ((ev mz az).mpr fun hy => e y my hy z mz az)

include D in
theorem pair_read (i : Q.I (both R p q) n.val σ f) :
    ∃u g, Q.I p n.val σ u ∧ Q.I q n.val σ g ∧ EqualTruth (inL V) n.val f u g := by
  obtain ⟨a,b,c,h,s,t,v⟩ := D.and i
  obtain ⟨u,g,x,y,im⟩ := D.imp t
  obtain ⟨g',u',z,w,im'⟩ := D.imp v
  obtain rfl := D.single x w
  obtain rfl := D.single y z
  exact ⟨_,_,x,y,b,c,⟨a,h,s⟩,im,im'⟩

include D T in
theorem ex_read {k : ℕ} (hk : k≤2) (i : Q.I (neg R (allAt R k x (neg R p))) n.val σ f) :
    ∃g, Q.I p (R.S n).val (push σ false x n.val) g ∧
      ∀ v, Mem (inL V) v F.d → Sub (inL V) J.v v → Graph.OnDomain (inL V) v n.val →
      ∀ y, Mem (inL V) y F.c → Mem (inL V) y (domain F k) →
      ∀ z, Mem (inL V) z F.d → Val.Append (inL V) v y z →
      Graph.Entry (inL V) F.t g z → Graph.Entry (inL V) F.t f v := by
  obtain ⟨_,h,t⟩ := D.neg i
  obtain ⟨_,u,r⟩ := all_read D T hk t
  obtain ⟨_,l,j⟩ := D.neg u
  refine ⟨_,j,?_⟩
  intro v mv sub lv y my hy z mz az eg
  refine (node_iff L.H.innerCore F.row h (D.well i) mv ((fits_iff F.row mv).mpr lv)).mpr ?_
  intro t
  exact (show ¬Graph.Entry (inL V) F.t _ z from at_node L.H.innerCore F.row l
    ((r v mv sub lv).mp t y my hy z mz az)) eg
end
end R5TranslateLow
