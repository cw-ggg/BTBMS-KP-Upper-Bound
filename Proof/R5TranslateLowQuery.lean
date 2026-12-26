import R5TranslateLowGuard
import R5TranslateLowAlign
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
open R5TruthScheme (self_slot)

/-- 两边已有的参数用实值对齐。右边的新槽从当前元数开始。 -/
def Common (V : Relation U) (P v i j : U) := ∃z, Graph.Entry V P i z ∧ Graph.Entry V v j z

def QueryAt (F : Frame L) (P q a : Obj V) := Graph.OnDomain (inL V) P a ∧ F.Low q P

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
theorem query_iff {P a b c e m z H i x : Obj V} (u : QueryAt F P f a)
    (s : Check.Succ (inL V) a b) (t : Check.Succ (inL V) b c) (h : Check.Succ (inL V) c e)
    {S : Obj V → Obj V → Prop} (link : Align (inL V) e m f g S)
    (read : ∀ j k, S j k → Common (inL V) P v j k ∨
      j=a ∧ Graph.Entry (inL V) z k H ∨ j=b ∧ Graph.Entry (inL V) z k i ∨ j=c ∧ Graph.Entry (inL V) z k x)
    (sub : Sub (inL V) v z) (mz : Mem (inL V) z F.d) (lz : Graph.OnDomain (inL V) z m)
    (mH : Mem (inL V) H F.c) (mi : Mem (inL V) i F.c) (mx : Mem (inL V) x F.c) :
    F.eval f P H i x ↔ Graph.Entry (inL V) F.t g z := by
  letI : Nonempty (Obj V) := ⟨v⟩
  let K := L.H.innerCore
  have mp : Mem (inL V) P F.d := by
    obtain ⟨n,k,l,r⟩ := u.2.1
    exact (F.row.1.1 _).mpr ⟨n,k,l,fun _ _ y => (F.ad _).mpr (.inl (r _ _ y))⟩
  have eq {B C D : Obj V} (mb : Mem (inL V) B F.d) (ab : Val.Append (inL V) P H B)
      (mc : Mem (inL V) C F.d) (ac : Val.Append (inL V) B i C)
      (md : Mem (inL V) D F.d) (ad : Val.Append (inL V) C x D) :
      Graph.Entry (inL V) F.t f D ↔ Graph.Entry (inL V) F.t g z := by
    have lb := kp_push_length K F.row mb u.1 s ab
    have lc := kp_push_length K F.row mc lb t ac
    have ld := kp_push_length K F.row md lc h ad
    apply link.transfer K F.row md mz ld lz
    intro j k _ _ e₀
    rcases read j k e₀ with ⟨y,p,q⟩|⟨rfl,k⟩|⟨rfl,k⟩|⟨rfl,k⟩
    · exact ⟨y,(app_sub ad).move ((app_sub ac).move ((app_sub ab).move p)),sub.move q⟩
    · exact ⟨_,(app_sub ad).move ((app_sub ac).move ((ab.kp_entry K u.1).mpr (.inr ⟨rfl,rfl⟩))),k⟩
    · exact ⟨_,(app_sub ad).move ((ac.kp_entry K lb).mpr (.inr ⟨rfl,rfl⟩)),k⟩
    exact ⟨_,(ad.kp_entry K lc).mpr (.inr ⟨rfl,rfl⟩),k⟩
  constructor
  · rintro ⟨_,_,_,_,_,mb,ab,_,mc,ac,_,md,ad,r⟩
    exact (eq mb ab mc ac md ad).mp r
  intro r
  obtain ⟨B,mb,ab⟩ := F.row.1.2.2 _ mp _ mH
  obtain ⟨C,mc,ac⟩ := F.row.1.2.2 _ mb _ mi
  obtain ⟨D,md,ad⟩ := F.row.1.2.2 _ mc _ mx
  exact ⟨mp,mi,mx,mH,B,mb,ab,C,mc,ac,D,md,ad,(eq mb ab mc ac md ad).mpr r⟩

/-- 概括矩阵的查询不读待求的集合，也不读两个占位参数。 -/
def CAQuery (F : Frame L) (v m l g : Obj V) := ∃P q a b c e,
  QueryAt F P q a ∧ Check.Succ (inL V) a b ∧ Check.Succ (inL V) b c ∧ Check.Succ (inL V) c e ∧
  Align (inL V) e l q g (fun j k => Common (inL V) P v j k ∨ j=c ∧ k=m)

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
theorem collect {m l N : Obj V} {j : ℕ} (hj : j ≤ 1) (matchQ : CAQuery F v m l g)
    (lv : Graph.OnDomain (inL V) v N)
    (s : Check.Succ (inL V) N m) (t : Check.Succ (inL V) m l) :
    ∃ W, Mem (inL V) W F.c ∧ Mem (inL V) W (domain F (j+1)) ∧
      ∀ u, Mem (inL V) u F.d → Val.Append (inL V) v W u → ∀ x, Mem (inL V) x (domain F j) →
      Mem (inL V) x F.c → ∀ z, Mem (inL V) z F.d → Val.Append (inL V) u x z →
      (Mem (inL V) x W ↔ Graph.Entry (inL V) F.t g z) := by
  obtain ⟨P,q,a,b,c,e,k,ab,bc,ce,link⟩ := matchQ
  obtain ⟨i⟩ := F.B.model.real
  obtain ⟨⟨Y,ny⟩,⟨Z,rz⟩⟩ := F.comprehend k.2 L.numObj i
  have get : ∃ W, Mem (inL V) W F.c ∧ Mem (inL V) W (domain F (j+1)) ∧
      ∀ x, Mem (inL V) x (domain F j) → (Mem (inL V) x W ↔ F.eval q P L.numObj.val i.val.val x) := by
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · refine ⟨_,F.inside Y.val,(F.real_iff _).mpr ⟨Y,rfl⟩,?_⟩
      intro x hx
      obtain ⟨X,rfl⟩ := (F.num_iff _).mp hx
      exact ny X
    refine ⟨_,F.inside Z.val,(F.fam_iff _).mpr ⟨Z,rfl⟩,?_⟩
    intro x hx
    obtain ⟨X,rfl⟩ := (F.real_iff _).mp hx
    exact rz X
  obtain ⟨W,wc,wy,read⟩ := get
  refine ⟨W,wc,wy,?_⟩
  intro u mu au x hx mx z mz az
  have lu := kp_push_length L.H.innerCore F.row mu lv s au
  have lz := kp_push_length L.H.innerCore F.row mz lu t az
  refine (read x hx).trans (query_iff k ab bc ce link ?_ (fun _ h => app_sub az _ (app_sub au _ h))
    mz lz (F.inside L.numObj) (F.inside i.val) mx)
  rintro _ _ (p|⟨rfl,rfl⟩)
  · exact .inl p
  exact .inr (.inr (.inr ⟨rfl,(az.kp_entry L.H.innerCore lu).mpr (.inr ⟨rfl,rfl⟩)⟩))
end
end R5TranslateLow
