import R5TranslateRepresentBounded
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

/-- 以原始内部公式码归纳，槽图、求值行和读值均按实际数域量化。 -/
theorem transfer {W : Diagram R (ruleFor J R (entries L r) u o)}
    (D : Decoder R W.d Y W.I) (T : Tags J W)
    (inside : ∀ a i, Graph.Entry (inL V) r a i → Mem (inL V) i J.n)
    (one : ∀ a i j, Graph.Entry (inL V) r a i → Graph.Entry (inL V) r a j → i=j)
    (ok : R5TranslateSymbols.Compatible R J u o)
    (tr : Head.Trans (inL V) a) (row : RowTest (inL V) a d t) : Transfer J W d t := by
  intro s b i p e n σ τ v f w g cur
  obtain ⟨I⟩ := index R s
  have tst (k : N L) : CheckAt J W I b.val a d t k.val ↔ At J W s b d t k := check_iff I row
  have h : CheckAt J W I b.val a d t p.val := by
    apply R5TranslatePool.induction (bounded J W I) _ cur.syn
    intro k _ _ ih
    apply (tst k).mpr
    exact step tr row ⟨inside,one⟩ ok D T (fun j m => (tst j).mp (ih j m))
  exact (tst p).mp h i cur (e:=e) (n:=n) (σ:=σ) (τ:=τ) (v:=v) (f:=f) (w:=w) (g:=g)

open R5TranslateCombined.Eval (Setup)
open R5TranslateProgram (DiagramFor)
variable {C : Machine.Parts R5UpperChecker.checker} {flag : Bool} {h m : N L} {T S Z : Obj V}
  {W : DiagramFor J R (entries L r) h u} (data : Setup J R C h m r flag u W T S Z)
include data

/-- 内层小载体的实例只需另给传递性和该载体的真值表。 -/
theorem actual (tr : Head.Trans (inL V) a) (row : RowTest (inL V) a d t) : Transfer J W d t :=
  transfer data.placed.view.decode (R5TranslateLow.tags data.agreed _ W) data.routing.inside
    data.routing.one data.agreed tr row

/-- 由实际右行及换槽后的合法环境得到左译本，独立于将来查询的具体值。 -/
theorem copy {B H : Obj V} (img : W.I (code R e p) n.val σ f)
    (sub : Sub (inL V) J.n n.val) (maps : Maps L n.val B H τ) :
    ∃!g, W.I (code R e p) n.val τ g := by
  obtain ⟨_,syn⟩ := img.1
  exact W.fixed data.rules.2.2.2 data.rules.2.2.1 sub maps syn

/-- 不换槽时直接复用实际译本。 -/
theorem same (tr : Head.Trans (inL V) a) (row : RowTest (inL V) a d t)
    (cur : Cursor R s b i p) (rr : Reading F W e (moved R s i p) n σ v f)
    (sub : Sub (inL V) J.v v) (mw : Mem (inL V) w d) (lw : Graph.OnDomain (inL V) w n.val)
    (pw : Prefix J w) (slots : Slots R s e (moved R s i p) σ σ w v) :
    Graph.Entry (inL V) t f w ↔ Graph.Entry (inL V) F.t f v :=
  actual data tr row cur rr sub rr.image mw lw pw slots

/-- 传递载体直接取 L.c。所需的赋值域和真值表由原模型给出。 -/
theorem on_layer : ∃ d t, RowTest (inL V) L.c d t ∧ Transfer J W d t := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  obtain ⟨d,t,row⟩ := L.H.innerCore.satisfaction L.c
  exact ⟨d,t,row,actual data L.trans row⟩

/-- 同一张实际满足表也允许合法换槽。 -/
theorem on_frame : Transfer J W F.d F.t := actual data F.trans F.row
end
end R5TranslateRepresent
