import R5TranslateRepresentAtom
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5TranslateRepresent
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB R5TranslateVerified
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse Truth
open R5AdmissibleModel R5AdmissibleSemantics R5TranslateLow
open R5UpperTruth (Frame MemAt memAt_iff)
open R5TranslatePool (Diagram AtomRule Maps entries)
open R5TranslateRows (Decoder succ)
open R5TranslateSymbols (ruleFor)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)}
    {F : Frame L} {G : L.M} {J : F.Context G}
    {A : AtomRule (inL V)} {Q : Diagram R A} {Y : Obj V}
    {b i e p q x y n u o : N L} {a d t f g v w r : Obj V} {σ τ : Env L} {s : Bool}

/-- 译图、类型、赋值均为本次调用的实际数据。 -/

def Reads (J : F.Context G) (Q : Diagram R A) (s : Bool) (d t : Obj V) (p : N L) :=
  ∀ ⦃e n σ τ v f w g⦄, Reading F Q e p n σ v f → Sub (inL V) J.v v →
    Q.I (code R e p) n.val τ g → Mem (inL V) w d → Graph.OnDomain (inL V) w n.val →
    Prefix J w → Slots R s e p τ σ w v →
    (Graph.Entry (inL V) t g w ↔ Graph.Entry (inL V) F.t f v)

variable (D : Decoder R Q.d Y Q.I) (T : Tags J Q) (tr : Head.Trans (inL V) a)
    (row : RowTest (inL V) a d t)

include D T row in
theorem read_all {k : ℕ} (hk : k≤1) (i : Q.I (allAt R k x p) n.val τ f)
    (mv : Mem (inL V) v d) (dv : Graph.Entry (inL V) v (J.σ k) (domain F k))
    (lv : Graph.OnDomain (inL V) v n.val) :
    ∃g, Q.I p (R.S n).val (push τ false x n.val) g ∧
      (Graph.Entry (inL V) t f v ↔ ∀ y, Mem (inL V) y a → Mem (inL V) y (domain F k) →
        ∀ z, Mem (inL V) z d → Val.Append (inL V) v y z → Graph.Entry (inL V) t g z) := by
  obtain ⟨u,b,r,h₀,h,l,sc,c⟩ := D.gen false i
  obtain ⟨m,g,ta,ig,im⟩ := D.imp b
  have tag := T.tag k (by omega) ta
  have de : R5TranslateImp.domain k = k := by
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;> rfl
  simp only [push,and_self,↓reduceIte,de] at tag
  refine ⟨g,ig,?_⟩
  let H := L.H.innerCore
  have fit := (fits_iff row mv).mpr lv
  have ev {y z} (mz : Mem (inL V) z d) (az : Val.Append (inL V) v y z) :
      Graph.Entry (inL V) t u z ↔ (Mem (inL V) y (domain F k) → Graph.Entry (inL V) t g z) := by
    have lz := kp_push_length H row mz lv sc az
    have ey : Graph.Entry (inL V) z n.val y := (az.kp_entry H lv).mpr (.inr ⟨rfl,rfl⟩)
    rw [imp_iff H row im (D.well ta) (D.well ig) mz ((fits_iff row mz).mpr lz),
      (memAt_iff H row tag mz lz ey ((app_sub az).move dv)).2]
  constructor
  · intro e y my hy z mz az
    have gen : R5TruthLogic.All (inL V) n.val (R.S n).val none f u := ⟨r,h₀,h,⟨sc,h₀,l,rfl⟩,c⟩
    exact (ev mz az).mp (gen.use H row (D.well b) mv lv my mz az trivial e) hy
  intro e
  apply (node_iff H row h (D.well i) mv fit).mpr
  intro er
  obtain ⟨y,z,my,mz,az,et⟩ := (show SomeValue (inL V) a d t h₀ v from at_node H row l er)
  exact (show ¬Graph.Entry (inL V) t u z from at_node H row c et)
    ((ev mz az).mpr fun hy => e y my hy z mz az)

theorem Slots.narrow (k : Slots R s e p τ σ w v) (l : width R q ≤ width R p) : Slots R s e q τ σ w v :=
  fun j h i m => k j h i (m.trans_le l)

theorem Slots.extend {j : ℕ} {z B C : Obj V} (h : Slots R s e p τ σ w v)
    (ty : SoundSlots R F σ v (dep R p) (width R p) e)
    (k : R5TranslateLow.Quant R j u o e p q) (hj : j ≤ 1)
    (lw : Graph.OnDomain (inL V) w n.val) (lv : Graph.OnDomain (inL V) v n.val)
    (aw : Val.Append (inL V) w z B) (av : Val.Append (inL V) v z C) :
    Slots R s (bind R j e (fresh R q)) q (push τ false (fresh R q) n.val)
      (push σ false (fresh R q) n.val) B C := by
  intro l hl i hi use
  rcases k.2.2.1.2.classify hl hi with ⟨_,_,eq⟩|⟨x,hx,di,eq⟩
  · unfold fresh
    simp only [eq,push,and_self,↓reduceIte]
    exact ⟨_,(aw.kp_entry L.H.innerCore lw).mpr (.inr ⟨rfl,rfl⟩),
      (av.kp_entry L.H.innerCore lv).mpr (.inr ⟨rfl,rfl⟩)⟩
  rw [←k.2.1] at hx
  have ne := (ty l hl x hx).1.ne'
  rw [k.1] at ne
  obtain ⟨z,b,c⟩ := h l hl x hx (by
    intro z u
    rw [if_neg (by omega : l≠j)] at di
    exact di ▸ use z u)
  unfold fresh
  simp only [eq,push,ne,and_false,↓reduceIte]
  exact ⟨z,(app_sub aw).move b,(app_sub av).move c⟩

include D T tr row in
theorem quantifier {j : ℕ} (hj : j ≤ 1) (k : Binder R j p q) (ih : Reads J Q s d t q) :
    Reads J Q s d t p := by
  intro e n σ τ v f w g rr sv img mw lw pw slots
  obtain ⟨_,⟨_,_,step⟩,_⟩ := rr.call.quant k
  rw [step.2.2.2.2] at img
  obtain ⟨f',read,rhs⟩ := rr.quantifier D T sv k
  obtain ⟨g',next,lhs⟩ := read_all D T row hj img mw (pw.1 j hj) lw
  have sa : Sub (inL V) (domain F j) a := by
    obtain ⟨_,_,_,b⟩ := (row.1.1 _).mp mw
    exact tr _ (b _ _ (pw.1 j hj))
  have sc : Sub (inL V) (domain F j) F.c := by
    obtain ⟨_,_,_,b⟩ := (F.row.1.1 _).mp J.mv
    exact F.trans _ (b _ _ (domain_entry J j (by omega)))
  have pass {z B C} (hz : Mem (inL V) z (domain F j)) (mb : Mem (inL V) B d)
      (aw : Val.Append (inL V) w z B) (mc : Mem (inL V) C F.d) (av : Val.Append (inL V) v z C) :
      Graph.Entry (inL V) t g' B ↔ Graph.Entry (inL V) F.t f' C := by
    have lb := kp_push_length L.H.innerCore row mb lw (succ R _) aw
    refine ih (read _ hz _ mc av) (fun _ e => app_sub av _ (sv _ e)) next mb lb
      ⟨fun j hj => (app_sub aw).move (pw.1 j hj),?_⟩ (slots.extend rr.bound step hj lw rr.length aw av)
    intro l ml X Y b y
    obtain ⟨Z,hZ,_⟩ := lw.2 l (rr.length.domain (sv.move y))
    obtain rfl := lb.single b ((app_sub aw).move hZ)
    exact pw.2 _ ml _ _ hZ y
  rw [lhs,rhs]
  constructor
  · intro h z _ hz C mc av
    obtain ⟨B,mb,aw⟩ := row.1.2.2 _ mw _ (sa _ hz)
    exact (pass hz mb aw mc av).mp (h _ (sa _ hz) hz _ mb aw)
  intro h z _ hz B mb aw
  obtain ⟨C,mc,av⟩ := F.row.1.2.2 _ rr.row _ (sc _ hz)
  exact (pass hz mb aw mc av).mpr (h _ (sc _ hz) hz _ mc av)
end
end R5TranslateRepresent
