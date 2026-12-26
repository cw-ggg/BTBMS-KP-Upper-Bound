import R5TranslateLogicTaut
import R5TranslateLogicHead

/-! 等词代换保持元数，量词实例化在左边多一槽。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef Parse
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation R5TranslatePool
namespace R5TranslateLogic
variable {U : Type} {V : Relation U}

structure Mode (V : Relation U) where
  put : Bool
  base : U
  i : U
  j : U
  left : Mem V i base
  right : Mem V j base

namespace Mode
variable (M : Mode V) {n m x y : U}

def Slots (a b : U) := if M.put then R5TruthLogic.Offset V M.base (some M.j) a b
  else a=b ∨ a=M.i ∧ b=M.j

def Scale (n m : U) := Sub V M.base m ∧ (M.base=m ∨ Mem V M.base m) ∧
  (if M.put then Check.Succ V m n else n=m)

theorem fixed (h : Mem V x M.base) : M.Slots x x := by
  unfold Slots; split
  · exact .inl ⟨h,.inl rfl⟩
  exact .inl rfl

variable {M}

theorem Scale.more (H : Core V) (l : M.Scale n m) (a : Check.Succ V n x) (b : Check.Succ V m y) :
    M.Scale x y := by
  refine ⟨fun _ u => (b _).mpr (.inl (l.1 _ u)),.inr ((b _).mpr l.2.1.symm),?_⟩
  have c := l.2.2
  split at c <;> rename_i t <;> simp only [t,↓reduceIte]
  · rwa [← H.kp.same_succ c b]
  subst n; exact H.kp.same_succ a b

theorem Scale.extend (H : Core V) (l : M.Scale n m) :
    M.Slots n m ∧ ∀ a b, (Mem V a n ∨ a=n) → (Mem V b m ∨ b=m) → M.Slots a b →
      (Mem V a n ∧ Mem V b m) ∨ a=n ∧ b=m := by
  have c := l.2.2
  unfold Slots
  split at c <;> rename_i t <;> simp only [t,↓reduceIte]
  · exact ⟨.inr ⟨fun h => H.kp.asymmetric (l.1 _ h) (l.1 _ h),c⟩,
      R5TruthLogic.offset_lift H l.1 c l.2.1⟩
  subst n
  refine ⟨.inl rfl,?_⟩
  rintro a b k _ (rfl|⟨rfl,rfl⟩)
  · exact k.imp (fun v => ⟨v,v⟩) (fun v => ⟨v,v⟩)
  exact .inl ⟨l.1 _ M.left,l.1 _ M.right⟩

end Mode
end R5TranslateLogic

namespace GapStudy.Separation
open R5TranslateLogic R5TranslatePool
variable {U X : Type} [Nonempty U] {V : Relation U} {Γ : Set (X → U)}

theorem check_Slots (M : Mode V) {a b : X → U} (x : Term Γ a) (y : Term Γ b) :
    Def V Γ (fun z => M.Slots (a z) (b z)) := by
  unfold Mode.Slots; split
  · simp only [R5TruthLogic.Offset,Option.some.injEq]; kp_form
  kp_form

theorem check_Scale (M : Mode V) {a b : X → U} (x : Term Γ a) (y : Term Γ b) :
    Def V Γ (fun z => M.Scale (a z) (b z)) := by
  unfold Mode.Scale; split <;> kp_form

theorem check_InNode {L : Layer V} (t : ℕ) {f n u : X → Obj V}
    {Δ : Set (X → Obj V)} (a : Term Δ f) (b : Term Δ n) (c : Term Δ u) :
    Def (inL V) Δ (fun z => InNode L t (f z) (n z) (u z)) := inNode_def L t a b c

end GapStudy.Separation
