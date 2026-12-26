import R5CASmall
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

variable {j : ℕ}

/-- 在给定长度处验证追加，公式所有量词都有界。 -/
def Extra (V : Relation U) (P m x z : U) := Sub V P z ∧ Graph.Entry V z m x ∧
  ∀ y, Mem V y z → Mem V y P ∨ Graph.Pair V y m x

omit [Nonempty U] in
theorem extra_iff {P m x z : U} (H : GapStudy.Separation.Core V)
    (l : Graph.OnDomain V P m) (a : Val.Append V P x z) : Extra V P m x z := by
  obtain ⟨n,_,u,h,s⟩ := a
  obtain rfl := H.same_length l u
  exact ⟨fun _ r => (s _).mpr (.inl r),h,fun _ t => (s _).mp t⟩

omit [Nonempty U] in
theorem extra_eq {P m x z z' : U} (H : GapStudy.Separation.Core V)
    (a : Extra V P m x z) (b : Extra V P m x z') : z=z' := by
  have incl {y w} (p : Extra V P m x y) (q : Extra V P m x w) : Sub V y w := by
    intro i mi
    rcases p.2.2 i mi with h|h
    · exact q.1 _ h
    obtain ⟨t,k,e⟩ := q.2.1
    exact H.same_pair e h ▸ k
  exact H.ext _ _ fun _ => ⟨incl a b _,incl b a _⟩

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
theorem Small.separate (S : Small F) {P : L.M} (mp : Mem (inL V) P.val S.d.val)
    (l : Graph.OnDomain (inL V) P.val n.val) (mg : Mem (inL V) g L.c) (hj : j≤1) :
    ∃ W, Mem (inL V) W F.c ∧ Mem (inL V) W (domain F (j+1)) ∧
      ∀ x, Mem (inL V) x (domain F j) → ∃ z, Mem (inL V) z S.d.val ∧
        Val.Append (inL V) P.val x z ∧ (Mem (inL V) x W ↔ Graph.Entry (inL V) S.t.val g z) := by
  letI : Nonempty L.M := ⟨L.numObj⟩
  let H := L.H.innerCore
  let B := H.passage L.trans L.numObj.property
  let T := inner (inL V) L.c
  let f : L.M := ⟨g,mg⟩
  let D : L.M := if j=0 then L.numObj else F.B.D
  have eq : D.val=domain F j := by
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> rfl
  have inside : Mem T D S.a := by
    change Mem (inL V) D.val S.a.val
    rw [eq]
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · exact S.nums
    exact S.reals
  let ask := fun x => ∃ z, Mem T z S.d ∧ Extra T P (F.num n) x z ∧ Graph.Entry T S.t f z
  obtain ⟨W,h⟩ := L.model.separate D (P:=ask) (by unfold ask Extra GapStudy.Separation.Sub; kp_form)
  have incl : Sub (inL V) W.val (domain F j) := by
    intro x mx
    rw [← eq]
    exact ((h ⟨x,L.trans _ W.property _ mx⟩).mp mx).1
  refine ⟨W.val,F.inside W,?_,?_⟩
  · rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · exact (F.shared _).mpr incl
    exact (F.families _).mpr ⟨W.property,incl⟩
  intro x mx
  rw [← eq] at mx
  let X : L.M := ⟨x,L.trans _ D.property _ mx⟩
  obtain ⟨z,mz,az⟩ := S.innerRow.1.2.2 P mp X (S.trans _ inside _ mx)
  refine ⟨z.val,mz,(B.kp_append H z P X).mp az,?_⟩
  have test := extra_iff (core F.B) ((B.onDomain P (F.num n)).mpr l) az
  refine (h X).trans ((and_iff_right (show Mem T X D from mx)).trans (Iff.trans ?_ (B.entry S.t f z)))
  constructor
  · rintro ⟨y,_,v,t⟩
    obtain rfl := extra_eq (core F.B) v test
    exact t
  exact fun e => ⟨_,mz,test,e⟩
end
end R5CA
