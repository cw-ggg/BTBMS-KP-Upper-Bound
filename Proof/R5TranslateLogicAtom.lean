import R5TranslateLogicPairs

/-! 同号原子用同一展开式，且只读两个实参和固定前缀。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5TranslateLogic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef Parse
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R5AdmissibleModel R5UpperKB R5UpperTranslation R5TranslatePool
open R5TranslateSymbols R5TranslateImp R5TranslateEnd
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    {F : R5UpperTruth.Frame L} {G : L.M} {J : F.Context G}
    {D : AtomRule (inL V)} {base : Obj V}

def Uniform (L : Layer V) (D : AtomRule (inL V)) (base : Obj V) := ∃ k : ℕ,
  ∀ (M : Mode (inL V)), Sub (inL V) base M.base →
  ∀ {n m a i j x y f g}, D.read n a i j f → D.read m a x y g → M.Slots i x → M.Slots j y →
    ∃ (p : Formula) (σ τ : ℕ → Obj V), tall p ≤ k ∧ (∀ s, M.Slots (σ s) (τ s)) ∧
      InBuild L n σ p f ∧ InBuild L m τ p g

theorem eq_uniform (L : Layer V) (b : Obj V) : Uniform L (equality L) b := by
  refine ⟨1,fun M _ _ _ _ i j x y _ _ u v p q =>
    ⟨.eq 1 2,names i i j,names x x y,le_rfl,?_,u,v⟩⟩
  intro k; unfold names; split_ifs <;> assumption

variable [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)} {d e : N L}

theorem bound_relation (i : ℕ) : tall (relation i) ≤ tall (relation 5) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 => exact tall_pos _
  | _ + 5 => exact le_rfl

theorem uniform (agree : Compatible R J d e) (a : Uniform L D J.n) :
    Uniform L (ruleFor J R D d e) J.n := by
  obtain ⟨k,h⟩ := a
  refine ⟨max (tall (relation 5)) k,?_⟩
  intro M sub n m b i j x y f g u v p q
  by_cases hit : Named (env R d e) 9 b
  · obtain ⟨t,mt,rfl⟩ := hit
    have r := recover_atom J R D agree u
    have s := recover_atom J R D agree v
    have named : Named (env R d e) 9 (env R d e t).val := ⟨t,mt,rfl⟩
    obtain ⟨_,_,_,a₁,_⟩ := (on_named (C:=catalogue J) (D:=D) named).mp u
    obtain ⟨_,_,_,a₂,_⟩ := (on_named (C:=catalogue J) (D:=D) named).mp v
    refine ⟨relation t,args J.σ t i j,args J.σ t x y,(bound_relation t).trans (le_max_left _ _),
      ?_,⟨a₁,r⟩,⟨a₂,s⟩⟩
    intro z
    match z with
    | 0 => exact p
    | 1 => exact q
    | 2 => exact M.fixed (sub _ (J.slots (domain t)))
    | _+3 => exact M.fixed (sub _ (J.slots (port (t-5))))
  obtain ⟨p',σ,τ,b',w,r,s⟩ := h M sub ((elsewhere hit).mp u) ((elsewhere hit).mp v) p q
  exact ⟨p',σ,τ,b'.trans (le_max_right _ _),w,r,s⟩

end
end R5TranslateLogic
