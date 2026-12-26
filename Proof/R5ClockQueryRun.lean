import R5ClockQueryRead
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ClockQuery
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB R5TranslateVerified R5TranslateLow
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
    {p q x y d w n b e i : N L} {f g v u : Obj V} {σ τ : Env L}
open R5TranslateRepresent (Transfer)
open R5TranslatePool (Supplies)
open GapStudy.RealClock (Restricts)
local instance runM : Nonempty L.M := ⟨L.numObj⟩

/-- 对每一张传递载体上的内层满足表应用同一个代表定理。 -/
def Transfers (J : F.Context G) (Q : Diagram R A) := ∀ ⦃a d t⦄, Head.Trans (inL V) a →
  RowTest (inL V) a d t → Transfer J Q d t

variable {P z W : Obj V} {q₀ p₀ a : L.M}

theorem read_at (tr : Transfers J Q) (k : Params J v n.val P)
    (au : Val.Append (inL V) P L.H.natural p₀.val)
    (safe : Head.Trans (inL V) a.val) (sm : Val.FunctionTo (inL V) a.val p₀.val)
    (reals : Sub (inL V) F.B.D.val a.val)
    (s : Slots R σ e (moved R true R.zero b) (Start R F v n))
    (cur : Cursor R true b R.zero b) (sub : Sub (inL V) J.v v) (lv : Graph.OnDomain (inL V) v n.val)
    (H : F.B.model.F) (i x : F.B.model.R)
    (h : Tail R n v z W i.val.val H.val.val x.val.val)
    (r : Reading F Q e (moved R true R.zero b) (ar R n) σ z f)
    (img : Q.I (code R e (moved R true R.zero b)) (ar R n).val (flipped R n σ) q₀.val) :
    ReadAt (L.named F.Z) a q₀ p₀ H.val i.val x.val ↔ Graph.Entry (inL V) F.t f z := by
  letI : Nonempty (Obj V) := ⟨v⟩
  let K := core F.B
  let win := R5UpperTruth.window L F.Z
  obtain ⟨c,ad⟩ := K.kp.adjoin a H.val
  obtain ⟨d,t,row⟩ := K.satisfaction c
  have ad' : Adjoins (inL V) a.val H.val.val c.val := lift_adjoin win ad
  have rt : RowTest (inL V) c.val d.val t.val := (win.kp_row_absolute L.H.innerCore c d t).mp row
  have inc : Sub (inL V) a.val c.val := fun _ m => (ad' _).mpr (.inl m)
  have trans : Head.Trans (inL V) c.val := by
    intro y m j l
    apply inc
    rcases (ad' _).mp m with m|rfl
    · exact safe _ m _ l
    exact reals _ (((F.families _).mp ((F.fam_iff _).mpr ⟨H,rfl⟩)).2 j l)
  have mu : Mem (inL V) p₀.val d.val := by
    obtain ⟨k,fin,len,rng⟩ := sm
    exact (rt.1.1 _).mpr ⟨k,fin,len,fun _ _ l => inc _ (rng _ _ l)⟩
  rw [read_iff K (A:=a) (G:=H.val) ad row,query_abs win L.H.innerCore]
  exact query rt k mu au ((ad' _).mpr (.inr rfl)) (inc _ (reals _ i.property))
    (inc _ (reals _ x.property)) s cur sub lv h r img (tr trans rt)

/-- 与时钟行逐值接口同型。左图像在求解前固定，右图像就是原行中的矩阵。 -/
def Run (F : Frame L) (Q : Diagram R A) (b n : N L) (σ : Env L)
    (v : Obj V) (I E : F.B.model.F) (g : Obj V) :=
  ∃ W : F.B.model.F, ∀ i, F.B.model.upper i I → ∃ H, Restricts F.B.ground I E W i H ∧
    ∀ (x : F.B.model.R) u w y z, Mem (inL V) u F.d → Val.Append (inL V) v W.val.val u →
      Mem (inL V) w F.d → Val.Append (inL V) u i.val.val w →
      Mem (inL V) y F.d → Val.Append (inL V) w H.val.val y →
      Mem (inL V) z F.d → Val.Append (inL V) y x.val.val z →
      Reading F Q (e₄ R b) b (ar R n) (actual R σ b n) z g →
        (F.B.ground.edge W i x ↔ Graph.Entry (inL V) F.t g z)

/-- 只需受检时钟壳、原始矩阵图像和外层类型。参数列、对调图像和内层载体均在选解之前取得。 -/
theorem run (tr : Transfers J Q) (sup : Supplies A J.n L)
    (h : Clock R b p) (mv : Mem (inL V) v F.d) (sub : Sub (inL V) J.v v)
    {I E : F.B.model.F} (clock : GapStudy.RealClock.Clock F.B.ground I E) :
    let B := moved R true R.zero b
    TypedAt R F σ v n.val (dep R (ax R B)) (width R (ax R B)) →
    Q.I (code R (e₄ R B) B) (ar R n).val (actual R σ B n) g → Run F Q B n σ v I E g := by
  letI : Nonempty (Obj V) := ⟨v⟩
  obtain ⟨o,c,hc,_⟩ := h
  rw [ax_eq] at c hc
  intro B ty img
  have s := start hc.root c ty
  have m : Sub (inL V) J.n n.val := by
    intro j mj
    obtain ⟨_,r,_⟩ := J.len.2 j mj
    exact ty.1.domain (sub.move r)
  obtain ⟨q,img',mq⟩ := swapped_image sup m img
  obtain ⟨P,k⟩ := params mv sub ty.1
  obtain ⟨D,dom⟩ := L.H.innerCore.valuations L.c
  obtain ⟨u,mu,au⟩ := dom.2.2 _ ((dom.1 _).mpr k.small) _ L.numObj.property
  have sm := (dom.1 _).mp mu
  let p₀ : L.M := ⟨u,L.finite_parameters sm⟩
  let q₀ : L.M := ⟨q,mq⟩
  obtain ⟨a,safe,pa,reals⟩ := carrier F p₀ sm
  obtain ⟨W,_,rows⟩ := internal_scheme F.B I E clock a q₀ p₀
  refine ⟨W,?_⟩
  intro i hi
  obtain ⟨H,prior,ans⟩ := rows i hi
  refine ⟨H,prior,?_⟩
  intro x l w y z ml al mw aw my ay mz az r
  have tail := four (R:=R) F.row ty.1 ml al mw aw my ay mz az
  exact (ans x).trans (read_at (p₀:=p₀) (q₀:=q₀) tr k au safe pa reals s o.root sub ty.1 H i x tail r img')
end
end R5ClockQuery
