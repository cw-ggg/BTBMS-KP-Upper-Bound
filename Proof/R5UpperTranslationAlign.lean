import R5UpperTranslationTree
import R5UpperTranslationShift

/-! 同一原码的两份局部翻译推出改名证书，不要求行号或树深是标准数。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5UpperTranslation
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5TruthLogic
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    {σ τ : Env L} {n m f g d e : Obj V} {I J : Image L} {P S : Obj V → Obj V → Prop}

def MatchSlots (S : Obj V → Obj V → Prop) (σ τ : Env L) := ∀ s j, S (σ s j) (τ s j)

variable [LinearOrder (N L)]

theorem MatchSlots.push (a : MatchSlots S σ τ) (s : Bool) (x : N L) (b : S n m) :
    MatchSlots S (push σ s x n) (push τ s x m) := by
  intro t i
  unfold R5UpperTranslation.push
  split
  · exact b
  exact a _ _

variable [_root_.Zero (N L)] {R : RawModel (E L)} {x k : N L}

/-- 只需在有量词的节点同步新增槽，并在两侧截断的槽图上排除捕获。 -/
def Extend (S : Obj V → Obj V → Prop) (n m : Obj V) := S n m ∧
  ∀ i j, (Mem (inL V) i n ∨ i=n) → (Mem (inL V) j m ∨ j=m) → S i j →
    (Mem (inL V) i n ∧ Mem (inL V) j m) ∨ i=n ∧ j=m

theorem align (a : Layout R d I) (b : Layout R e J) (u : Syntax R x k)
    (l : I k n σ f) (r : J k m τ g) (s : MatchSlots S σ τ)
    (rel : R.left k = num R 1 → Aligned (inL V) P S n m f g)
    (ext : R.left k = num R 5 ∨ R.left k = num R 6 → Extend S n m)
    (ch : ∀ t, Child R k t → ∀ i j ρ η p q, I t i ρ p → J t j η q → MatchSlots S ρ η → P p q) :
    Aligned (inL V) P S n m f g := by
  rcases u.root R with ⟨t,_⟩|⟨t,_⟩|⟨t,_⟩|⟨t,c,_⟩|⟨t,c,h,_⟩|⟨t,c,_⟩|⟨t,c,_⟩
  · obtain ⟨_,y,p⟩ := a.atom false l t
    obtain ⟨_,z,q⟩ := b.atom false r t
    exact .inl ⟨_,_,_,_,_,_,p,q,s _ _,s _ _,.inl ⟨y,z⟩⟩
  · exact rel t
  · obtain ⟨_,y,p⟩ := a.atom true l t
    obtain ⟨_,z,q⟩ := b.atom true r t
    exact .inl ⟨_,_,_,_,_,_,p,q,s _ _,s _ _,.inr ⟨y,z⟩⟩
  · obtain ⟨_,y,p⟩ := a.neg l t c
    obtain ⟨_,z,q⟩ := b.neg r t c
    exact .inr (.inl ⟨_,_,y,z,ch _ c _ _ _ _ _ _ p q s⟩)
  · obtain ⟨_,_,_,y,p,v,w⟩ := a.and l t c h
    obtain ⟨_,_,_,z,q,v',w'⟩ := b.and r t c h
    exact .inr (.inr (.inl ⟨_,_,_,_,_,_,y,z,p,q,ch _ c _ _ _ _ _ _ v v' s,
      ch _ h _ _ _ _ _ _ w w' s⟩))
  · obtain ⟨_,_,y,_,p⟩ := a.bind false l t c
    obtain ⟨_,_,z,_,q⟩ := b.bind false r t c
    have j := ext (.inl t)
    exact .inr (.inr (.inr ⟨_,_,y,z,ch _ c _ _ _ _ _ _ p q (s.push _ _ j.1),j.2⟩))
  obtain ⟨_,_,y,_,p⟩ := a.bind true l t c
  obtain ⟨_,_,z,_,q⟩ := b.bind true r t c
  have j := ext (.inr t)
  exact .inr (.inr (.inr ⟨_,_,y,z,ch _ c _ _ _ _ _ _ p q (s.push _ _ j.1),j.2⟩))

/-- 位于同一原码的两译本通过局部方程对齐。辅助子树允许单独证明对齐。 -/
theorem ren {T : Obj V → Obj V → Prop}
    (a : Layout R d I) (b : Layout R e J) (l : I k n σ f) (r : J k m τ g)
    (pd : BinaryDef (inL V) P) (sd : BinaryDef (inL V) S) (pair : P f g)
    (root : ∀ i j, Mem (inL V) i n → Mem (inL V) j m → S i j → T i j)
    (rows : ∀ p q i j, Well (inL V) p i → Well (inL V) q j → P p q →
      Aligned (inL V) P S i j p q ∨
      ∃ t y ρ η, Syntax R y t ∧ I t i ρ p ∧ J t j η q ∧ MatchSlots S ρ η ∧
        (R.left t = num R 1 → Aligned (inL V) P S i j p q) ∧
        (R.left t = num R 5 ∨ R.left t = num R 6 → Extend S i j) ∧
        ∀ z, Child R t z → ∀ u v ξ ζ c w, I z u ξ c → J z v ζ w → MatchSlots S ξ ζ → P c w) :
    Ren (inL V) n m f g T := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  apply Ren.of_alignment L.H.innerCore (a.well l) (b.well r) pd sd pair root
  intro p q i j wp wq c
  rcases rows p q i j wp wq c with h|⟨_,_,_,_,u,v,w,s,z,t,h⟩
  · exact h
  exact align a b u v w s z t h

end
end R5UpperTranslation
