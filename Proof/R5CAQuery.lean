import R5CASlots
import R5TranslateCombinedCaValues
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5CA
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB R5TranslateVerified
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse Truth BoundedDef
open R5AdmissibleModel R5AdmissibleSemantics
open R5UpperTruth (Frame MemAt EqualTruth Both memAt_iff)
open R5TranslatePool (Diagram AtomRule Maps)
open R5TranslateRows (Decoder succ)
open R5TranslateLow
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)}
    {F : Frame L} {G : L.M} {J : F.Context G}
    {A : AtomRule (inL V)} {Q : Diagram R A} {Y : Obj V}
    {p q x y d w n b e i : N L} {f g v u z : Obj V} {σ : Env L}
open R5TranslateRepresent (Transfer)
open R5TranslateCombined.Eval (kind CaTruth CaAt ca_at)
open GapStudy.ThreeSort (Kind)

/-- 内层的预留槽取 ω，最后一槽取测试对象。先在 M 内分离，后传回外表。 -/
theorem witness {k : Kind} (h : CA R k b p)
    (tr : ∀ S : Small F, Transfer J Q S.d.val S.t.val)
    (img : Q.I (code R (R5TranslateLow.bind R (kind k) (init R (R.S (dep R (moved R false R.zero b))))
      (fresh R (moved R false R.zero b))) (moved R false R.zero b)) (R.S (R.S n)).val
      (push (push σ false R.zero n.val) false (fresh R (moved R false R.zero b)) (R.S n).val) g)
    (mv : Mem (inL V) v F.d) (sub : Sub (inL V) J.v v)
    (t : TypedAt R F σ v n.val (R.S (dep R (moved R false R.zero b)))
      (R5TranslateLow.width R (moved R false R.zero b))) : CaTruth F (kind k) v g := by
  let H := L.H.innerCore
  let B := H.passage L.trans L.numObj.property
  have mg := Q.pool.inside _ (Q.layout.child img).1
  obtain ⟨S,P,mp,lp,keep⟩ := small_table mv t.1
  obtain ⟨u,mu,ap⟩ := S.innerRow.1.2.2 P mp L.numObj S.nums
  have au := (B.kp_append H u P L.numObj).mp ap
  have lu := kp_push_length H S.row mu lp (succ R _) au
  obtain ⟨W,mw,tw,read⟩ := S.separate mu lu mg (show kind k≤1 by cases k <;> decide)
  refine ⟨W,mw,tw,?_⟩
  intro y my ay x hx _ z mz az
  obtain ⟨Z,mZ,aZ,ans⟩ := read x hx
  have lZ := kp_push_length H S.row mZ lu (succ R _) aZ
  have ly := kp_push_length H F.row my t.1 (succ R _) ay
  have sz : Sub (inL V) v z := fun _ a => app_sub az _ (app_sub ay _ a)
  have sZ : Sub (inL V) P.val Z := fun _ a => app_sub aZ _ (app_sub au _ a)
  have r := (ca_matrix (Q:=Q) (F:=F) (n:=n) (σ:=σ) (v:=v) h).2 g img t y W x z my ay hx mz az
  exact ans.trans (tr S h.1.root r (fun _ a => sz _ (sub _ a)) img mZ lZ
    (keep.prefix sub sZ lZ) (common_slots h t keep sz sZ (X:=x)
      ((az.kp_entry H ly).mpr (.inr ⟨rfl,rfl⟩)) ((aZ.kp_entry H lu).mpr (.inr ⟨rfl,rfl⟩))))

theorem at_ca {k : Kind} (h : CA R k b p)
    (tr : ∀ S : Small F, Transfer J Q S.d.val S.t.val) : CaAt J Q k b n σ := by
  dsimp only [CaAt]
  intro _ _ g _ img v mv sub _ t
  exact .inl (witness h tr img mv sub t)

open R5TranslateProgram (DiagramFor)
open R5TranslatePool (entries)
open R5TranslateCombined.Eval (Setup Pending Direct)
open R5TranslateRec (matrixCode)
open R5TranslateEval (P)
variable {h : N L} {r T S c : Obj V} {flag : Bool} {W : DiagramFor J R (entries L r) h d}

theorem pending_of_transfer (a : Setup J R P h b r flag d W T S c)
    (tr : ∀ Z : Small F, Transfer J W Z.d.val Z.t.val) (v : Pending J W i n σ g)
    {k : Kind} (ca : CA R k (matrixCode R (slot R h i)) (stmt R h i)) :
    TrueLine (inL V) F.c F.d F.t J.v n.val g :=
  ca_at a.placed.view.decode (R5TranslateLow.tags a.agreed _ W) ca v.image.2 (at_ca ca tr)

theorem direct_of_transfer (a : Setup J R P h b r flag d W T S c)
    (tr : ∀ Z : Small F, Transfer J W Z.d.val Z.t.val)
    (clock : ∀ i n σ g, Pending J W i n σ g → Clock R (matrixCode R (slot R h i)) (stmt R h i) →
      TrueLine (inL V) F.c F.d F.t J.v n.val g) : Direct J W := by
  intro i n σ g v
  rcases v.low with ca|ca|t
  · exact pending_of_transfer a tr v ca
  · exact pending_of_transfer a tr v ca
  exact clock i n σ g v t
end
end R5CA
