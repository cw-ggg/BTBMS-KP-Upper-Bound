import R5TranslateShifts
import R5TranslateSymbolsRule

/-! 扩充目录按原关系号选择固定模板。等式实例只提供句法。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5TranslateShifts
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA R5TranslatePool R5AdmissibleModel R5UpperTranslation R5UpperKB
open R5TranslateImp R5TranslateEnd R5TranslateSymbols
open R5TranslateRows (Shifts)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)

theorem equality_templates (L : Layer V) (base : Obj V) : Templates (equality L) base := by
  intro a
  refine ⟨.eq 1 2,fun i j => names i i j,?_,fun _ _ _ _ l => l.2⟩
  intro k
  unfold names
  by_cases x : k=0
  · exact .inl fun _ _ => if_pos x
  by_cases y : k=1
  · exact .inl fun _ _ => by simp only [if_neg x,if_pos y]
  exact .inr (.inl fun _ _ => by simp only [if_neg x,if_neg y])

/-- 程序图槽可以随关系号变化。同一关系号使用固定的前缀槽。 -/
theorem entries_templates {base route : Obj V}
    (inside : ∀a r, Graph.Entry (inL V) route a r → Mem (inL V) r base)
    (one : ∀a i j, Graph.Entry (inL V) route a i → Graph.Entry (inL V) route a j → i=j) :
    Templates (entries L route) base := by
  intro a
  by_cases hit : ∃r, Graph.Entry (inL V) route a r
  · obtain ⟨r,p⟩ := hit
    refine ⟨Graph.entry 0 1 2,fun i j => names r i j,?_,?_⟩
    · intro k
      unfold names
      by_cases x : k=0
      · exact .inr (.inr ⟨r,inside a r p,fun _ _ => if_pos x⟩)
      by_cases y : k=1
      · exact .inl fun _ _ => by simp only [if_neg x,if_pos y]
      exact .inr (.inl fun _ _ => by simp only [if_neg x,if_neg y])
    rintro _ _ _ _ ⟨z,_,u,_,b⟩
    rw [one a r z p u]; exact b
  refine ⟨.eq 0 1,fun i _ _ => i,fun _ => .inl fun _ _ => rfl,?_⟩
  rintro _ _ _ _ ⟨r,_,u,_⟩
  exact (hit ⟨r,u⟩).elim

variable [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)}
    {d e h : N L} {A : AtomRule (inL V)}

theorem rule_templates (c : Compatible R J d e) (t : Templates A J.n) :
    Templates (ruleFor J R A d e) J.n := by
  intro a
  by_cases hit : Named (env R d e) 9 a
  · obtain ⟨p,θ,v,r⟩ := catalogue_templates J c a
    exact ⟨p,θ,v,fun m i j f b => r m i j f ((on_named hit).mp b)⟩
  obtain ⟨p,θ,v,r⟩ := t a
  exact ⟨p,θ,v,fun m i j f b => r m i j f ((elsewhere hit).mp b)⟩

theorem shifts_rule (Q : Diagram R (ruleFor J R A d e)) (sh : Shared J (tests fuel d e))
    (ok : Check R h) (t : Templates A J.n) :
    Shifts R h (fun p n σ f => Sub (inL V) J.n n ∧ Q.I p n σ f) :=
  of_templates Q (rule_templates J (compatible R J (faithful R) sh) t) ok

theorem shifts_equality (Q : Diagram R (ruleFor J R (equality L) d e))
    (sh : Shared J (tests fuel d e)) (ok : Check R h) :
    Shifts R h (fun p n σ f => Sub (inL V) J.n n ∧ Q.I p n σ f) :=
  shifts_rule J Q sh ok (equality_templates L J.n)

end
end R5TranslateShifts
