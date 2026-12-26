import R5TranslateLogicAlign

/-! 根部的数值改名在同元数下给 Ren，在绑定矩阵下给 Put。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5TranslateLogic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef Parse
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation R5TranslatePool
open R5TruthLogic (Ren Put Aligned)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V} [LinearOrder (N L)]
    [_root_.Zero (N L)] {R : RawModel (E L)} {D : AtomRule (inL V)} {Q : Diagram R D}
    {M : Mode (inL V)} {n m f g base : Obj V} {σ τ : Env L} {p q x y : N L} {s : Bool}

theorem rename_pair (uniform : Uniform L D base) (sub : Sub (inL V) base M.base)
    (r : Rename R s x y p q) (u : Q.I p n σ f) (v : Q.I q m τ g) (l : M.Scale n m)
    (same : ∀ t i, ¬(t=s ∧ i=x) → M.Slots (σ t i) (τ t i)) (hit : M.Slots (σ s x) (τ s y)) :
    ∃ P, R5TruthLogic.BinaryDef (inL V) P ∧ P f g ∧
      ∀ a b n m, Well (inL V) a n → Well (inL V) b m → P a b → Aligned (inL V) P M.Slots n m a b := by
  obtain ⟨live,forest,root⟩ := r
  have z : target R (init R s x y q) = q := by cases s <;> simp [target,init,R.right_pair]
  have b : p < R.S p := by rw [R.s]; exact R.M.lt_next _
  refine alignment uniform sub forest (Q:=Q) ⟨_,_,b,live,n,m,σ,τ,l,u,by rw [z]; exact v,?_⟩
  rintro t i _ ⟨a,_,rfl⟩
  by_cases e : t=s
  · subst t
    rcases (root _ a).1 with ⟨j,k⟩|⟨j,k⟩
    · rw [k,j]; exact hit
    rw [k]; exact same _ _ (fun h => j h.2)
  have b := same t i (fun h => e h.1)
  have j : t = !s := by cases t <;> cases s <;> first | rfl | exact (e rfl).elim
  subst t; rw [(root _ a).2]; exact b

theorem replacement (uniform : Uniform L D base) (sub : Sub (inL V) base n)
    (r : Rename R false x y p q) (u : Q.I p n σ f) (v : Q.I q n σ g) :
    Ren (inL V) n n f g (fun a b => a=b ∨ a=σ false x ∧ b=σ false y) := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  let A : Mode (inL V) := ⟨false,n,_,_,Q.layout.slots u false x,Q.layout.slots u false y⟩
  obtain ⟨P,d,h,z⟩ := rename_pair (M:=A) uniform sub r u v ⟨fun _ a => a,.inl rfl,rfl⟩
    (fun _ _ _ => .inl rfl) (.inr ⟨rfl,rfl⟩)
  exact R5TruthLogic.Ren.of_alignment L.H.innerCore (Q.layout.well u) (Q.layout.well v) d
    (S:=A.Slots) (D1.bounded (by kp_form)) h (fun _ _ _ _ i => i) z

theorem instance_put (uniform : Uniform L D base) (sub : Sub (inL V) base n)
    (r : Rename R s x y p q) (succ : Check.Succ (inL V) n m)
    (u : Q.I p m (push σ s x n) f) (v : Q.I q n σ g) : Put (inL V) n m (σ s y) f g := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  let A : Mode (inL V) := ⟨true,n,_,_,Q.layout.slots v s x,Q.layout.slots v s y⟩
  have same (t i) (b : ¬(t=s ∧ i=x)) : A.Slots (push σ s x n t i) (σ t i) := by
    rw [push,if_neg b]; exact A.fixed (Q.layout.slots v _ _)
  have hit : A.Slots (push σ s x n s x) (σ s y) := by
    rw [push,if_pos ⟨rfl,rfl⟩]
    exact .inl ⟨Q.layout.slots v _ _,.inr ⟨rfl,rfl⟩⟩
  obtain ⟨P,d,h,z⟩ := rename_pair (M:=A) uniform sub r u v ⟨fun _ a => a,.inl rfl,succ⟩ same hit
  exact R5TruthLogic.Put.of_alignment L.H.innerCore (Q.layout.well u) (Q.layout.well v) d h z

end
end R5TranslateLogic
