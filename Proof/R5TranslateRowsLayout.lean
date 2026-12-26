import R5TranslateRowsDecode

/-! 由上游 Layout 的局部方程恢复 Decoder。此桥不依赖具体语法池实现。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5TranslateRows
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V} [LinearOrder (N L)]
    [_root_.Zero (N L)] {R : RawModel (E L)} {d T : Obj V} {I : Image L}

theorem children {p x : N L} (s : Syntax R x p) :
    (R.left p = num R 3 → Child R p (R.right p)) ∧
    (R.left p = num R 4 → Child R p (R.left (R.right p)) ∧ Child R p (R.right (R.right p))) ∧
    (R.left p = num R 5 ∨ R.left p = num R 6 → Child R p (R.right (R.right p))) := by
  have e (j k : ℕ) : num R j = num R k ↔ j = k := (num_lt R).injective.eq_iff
  rcases s.root R with ⟨t,_⟩|⟨t,_⟩|⟨t,_⟩|⟨t,c,_⟩|⟨t,c,b,_⟩|⟨t,c,_⟩|⟨t,c,_⟩ <;>
    simp [t,e] <;> first | assumption | exact ⟨c,b⟩

theorem Decoder.of_layout (a : Layout R d I)
    (read : ∀ p (n : N L) f, Read R d T p n f ↔ ∃ σ, I p n.val σ f)
    (syn : ∀ {p n σ f}, I p n σ f → ∃ x, Syntax R x p)
    (single : ∀ {p n σ f g}, I p n σ f → I p n σ g → f = g) : Decoder R d T I := by
  refine ⟨read,fun l => a.well l,single,?_,?_,?_⟩
  · intro p n σ f l
    obtain ⟨_,u⟩ := syn l
    have t : R.left (R5UpperTranslation.neg R p) = num R 3 := R.left_pair _ _
    simpa only [R5UpperTranslation.neg,R.right_pair] using a.neg l t ((children u).1 t)
  · intro p q n σ f l
    obtain ⟨_,u⟩ := syn l
    have t : R.left (conj R p q) = num R 4 := R.left_pair _ _
    obtain ⟨r,s⟩ := (children u).2.1 t
    simpa only [conj,R.left_pair,R.right_pair] using a.and l t r s
  intro s x p n σ f l
  obtain ⟨_,u⟩ := syn l
  have t : R.left (ex R (tag s) x p) = num R (tag s) := R.left_pair _ _
  have c := (children u).2.2 (by rw [t]; cases s; exact .inl rfl; exact .inr rfl)
  obtain ⟨g,m,y,b,k⟩ := a.bind s l t c
  have eq : m = (R.S n).val := L.H.innerCore.ext _ _ (fun z => (b z).trans (succ R n z).symm)
  refine ⟨g,y,?_⟩
  simpa only [eq,ex,R.left_pair,R.right_pair] using k

end
end R5TranslateRows
