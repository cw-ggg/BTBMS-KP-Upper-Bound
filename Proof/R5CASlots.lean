import R5CASeparate
import R5TranslateRepresentSpec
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
open R5TranslateRepresent (Prefix Slots Transfer)
variable {P Z : Obj V}

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
theorem Preserves.fixed {i x : Obj V} (k : Preserves L v P) (h : Graph.Entry (inL V) v i x)
    (m : Mem (inL V) x L.c) : Graph.Entry (inL V) P i x := by
  obtain ⟨y,g,t,_⟩ := k i x h
  exact t m ▸ g

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
theorem Preserves.prefix (k : Preserves L v P) (s : Sub (inL V) J.v v) (r : Sub (inL V) P Z)
    (l : Graph.OnDomain (inL V) Z n.val) : Prefix J Z := by
  constructor
  · intro j hj
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · exact r.move (k.fixed (s.move (domain_entry J 0 (by decide))) L.numObj.property)
    exact r.move (k.fixed (s.move (domain_entry J 1 (by decide))) F.B.D.property)
  intro i _ X Y a b x y
  obtain ⟨z,g,_,t⟩ := k _ _ (s.move b)
  obtain rfl := l.single a (r.move g)
  exact (t x y).symm

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
theorem param {j : ℕ} (hj : j≤2) (m : Mem (inL V) v (domain F j)) : Mem (inL V) v L.c := by
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
  · exact L.trans _ L.numObj.property _ m
  · exact L.trans _ F.B.D.property _ m
  exact ((F.families _).mp m).1

/-- 两次追加后，受检槽只读旧的带类型参数或最后的测试对象。 -/
theorem common_slots {k : GapStudy.ThreeSort.Kind} (h : CA R k b p)
    (t : TypedAt R F σ v n.val (R.S (dep R (moved R false R.zero b)))
      (R5TranslateLow.width R (moved R false R.zero b)))
    (keep : Preserves L v P) (sz : Sub (inL V) v z) (sZ : Sub (inL V) P Z)
    {X : Obj V} (a : Graph.Entry (inL V) z (R.S n).val X)
    (a' : Graph.Entry (inL V) Z (R.S n).val X) :
    let j := GapStudy.ThreeSort.Tagged.KindIndex k
    let q := moved R false R.zero b
    let d := R.S (dep R q)
    let τ := push (push σ false R.zero n.val) false (R.S d) (R.S n).val
    Slots R false (R5TranslateLow.bind R j (init R d) (R.S d)) q τ τ Z z := by
  dsimp only
  intro l hl i hi _
  rcases h.2.2.1.classify hl hi with ⟨_,_,eq⟩|⟨m,hm,_,eq⟩
  · rw [eq]
    simp only [push,and_self,↓reduceIte]
    exact ⟨X,a',a⟩
  obtain ⟨lt,y,ey,ty⟩ := initial_slots h.2.1.1 t l hl m hm
  have ne := ((show R.zero ≤ R.S (R.S (dep R (moved R false R.zero b))) by
    rw [R.z]; exact R.M.zero _).trans_lt lt).ne'
  rw [eq]
  simp only [push,lt.ne',ne,and_false,↓reduceIte]
  exact ⟨y,sZ.move (keep.fixed ey (param hl ty)),sz.move ey⟩
end
end R5CA
