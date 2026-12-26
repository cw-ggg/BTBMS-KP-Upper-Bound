import R5TranslateRepresentChecks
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
open BoundedDef
open R5TranslatePool (Bundle)
open R5TranslateLogic (recoverMaps)
variable (J : F.Context G) (Q : Diagram R A) (I : Index R s)

/-- 真值转移的单项检验。四张名称表和两列赋值全部有界。 -/
def Verify (a d t z k n : Obj V) :=
  ∀ B, Mem (inL V) B L.c → ∀ H, Mem (inL V) H L.c → ∀ f, Mem (inL V) f Q.d →
    Bundle Q.P Q.g k n B H f →
  ∀ C, Mem (inL V) C L.c → ∀ K, Mem (inL V) K L.c → ∀ g, Mem (inL V) g Q.d →
    Bundle Q.P Q.g k n C K g →
  ∀ v, Mem (inL V) v F.d → R5AdmissibleSemantics.Fits (inL V) F.c v n → Sub (inL V) J.v v →
  ∀ w, Mem (inL V) w d → R5AdmissibleSemantics.Fits (inL V) a w n → CheckPrefix J a w →
    CheckSlots I F z C B w v → (Graph.Entry (inL V) t g w ↔ Graph.Entry (inL V) F.t f v)

def CheckAt (b a d t p : Obj V) :=
  let N := L.H.natural
  ∀ z, Mem (inL V) z N → Graph.Entry (inL V) Q.l z p →
  ∀ h, Mem (inL V) h N → Graph.Entry (inL V) Q.l h b → Graph.Entry (inL V) I.live z h →
  ∀ k, Mem (inL V) k N → Graph.Entry (inL V) I.out z k → Mem (inL V) k I.valid →
  ∀ n, Mem (inL V) n N → Verify J Q I a d t z k n

set_option maxHeartbeats 6800000 in
set_option maxRecDepth 5000 in
theorem bounded : Def (inL V) {id} (CheckAt J Q I b.val a d t) := by
  letI : Nonempty (Obj V) := ⟨a⟩
  unfold CheckAt
  simp only [Verify,R5AdmissibleSemantics.Fits,CheckPrefix,CheckSlots,CheckSort,GapStudy.Separation.Sub]
  apply dAll
  all_goals kp_form

variable {J Q}
theorem check_iff (row : RowTest (inL V) a d t) :
    CheckAt J Q I b.val a d t p.val ↔ At J Q s b d t p := by
  constructor
  · intro h i cur e n σ τ v f w g rr sv img mw lw pw slots
    let z := R.pair p (R.pair i e)
    obtain ⟨l,eq,u⟩ := activate cur rr.call rr.bound
    let k := code R e (moved R s i p)
    obtain ⟨ok,B,H,m,r⟩ := rr.image
    obtain ⟨_,C,K,c,r'⟩ := img
    have out : k=code R (stack R z) (part R s z) := by simp only [stack,part,z,k,R.left_pair,R.right_pair]
    refine h _ z.property ((Q.left z p).mpr (R.left_pair _ _).symm) _ l.property ((Q.left l b).mpr eq.symm)
      ((I.live_iff z l).mpr u) _ k.property ((I.out_iff z k).mpr out) ((I.valid_iff k).mpr ok)
      _ n.property _ m.fst.mem _ m.snd.mem _ r.1 ⟨m.fst.total m.fin,m.snd.total m.fin,r⟩
      _ c.fst.mem _ c.snd.mem _ r'.1 ⟨c.fst.total c.fin,c.snd.total c.fin,r'⟩
      _ rr.row ((fits_iff F.row rr.row).mpr rr.length) sv _ mw ((fits_iff row mw).mpr lw)
      ((prefix_iff row mw).mpr pw) ?_
    apply pack (z:=z) I rr.length c.fst m.fst
    · simpa only [stack,part,z,R.left_pair,R.right_pair] using rr.bound
    simpa only [stack,part,z,R.left_pair,R.right_pair] using slots
  intro h z mz ez l ml el u k mk out ok n mn B mb H mh f _ vf C mc K my g _ wg
    v mv lv sv w mw lw pw check
  let j : N L := ⟨z,mz⟩
  let q : N L := ⟨l,ml⟩
  let m : N L := ⟨n,mn⟩
  have eq := (Q.left j p).mp ez
  have eq' := (Q.left q b).mp el
  have eqk : k = (code R (stack R j) (part R s j)).val := congrArg Subtype.val
    ((I.out_iff j ⟨k,mk⟩).mp out)
  subst k
  obtain ⟨σ,vs⟩ := recoverMaps Q mn mb mh vf
  obtain ⟨τ,wt⟩ := recoverMaps Q mn mc my wg
  obtain ⟨cur,call,ty,slots⟩ := extract I (n:=m) ((I.live_iff j q).mp u) vs.fin wt.fst vs.fst check
  rw [eq,eq'] at h
  have syn := (I.valid_iff _).mp ok
  exact h _ cur (n:=m) ⟨call,⟨syn,B,H,vs,vf.2.2⟩,ty,mv,(fits_iff F.row mv).mp lv⟩ sv
    ⟨syn,C,K,wt,wg.2.2⟩ mw ((fits_iff row mw).mp lw) ((prefix_iff row mw).mp pw) slots
end
end R5TranslateRepresent
