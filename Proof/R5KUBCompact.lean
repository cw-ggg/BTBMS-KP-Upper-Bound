import R5KUBProduct

/-! 在同一个带标记模型中让所有高关系的归纳失败。紧致性只用纯一阶完备性及有限支撑。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace R5KUB
open OneY.PairPTO OneY.PairPTO.ACA Calibration Second R5KFullRoute
open OmegaY.PTO.Gap Thin Reduct GapStudy.Separation
open scoped Classical

def reject (i : ℕ) := Bare.ax (inductionOn i).neg

def background := Schema.Marked ∪ Bare.ax '' numberTruth

def theory := background ∪ reject '' {i | Tall (standard i)}

theorem pure : ∀ p ∈ theory, Formula.firstOrder p := by
  rintro _ ((e|⟨p,_,rfl⟩)|⟨i,_,rfl⟩)
  · exact Schema.marked_first e
  · exact Bare.ax_pure p
  · exact Bare.ax_pure _

variable {U : Type} {V : Relation U} {H : HeadData V}

theorem scene_iff [Nonempty U] (H : HeadData V) : Scene V H ↔ Schema.Models V background := by
  constructor
  · rintro ⟨h,t⟩ p (l|⟨q,l,rfl⟩)
    · exact h p l
    exact (Bare.valid_translation H q).mpr (t.base _ (.number l))
  intro h
  have m := Bare.Reglue.arithmetic H
  refine ⟨fun p l => h p (.inl l),m.existsSet,?_⟩
  intro p b
  cases b with
  | number l => exact (Bare.valid_translation H _).mp (h _ (.inr ⟨_,l,rfl⟩))
  | induction => exact m.base _ .induction
  | comp a b => exact m.base _ (.comp a b)

theorem reject_iff (H : HeadData V) (i : ℕ) :
    Valid V (fun _ => True) (reject i) ↔ ¬Claim H i := by
  letI : Nonempty U := ⟨H.omega⟩
  obtain ⟨_,g⟩ := Bare.named H
  letI : Nonempty (Num V) := g.frame.sorts.num
  obtain ⟨P,e⟩ := (Bare.Reglue.arithmetic H).existsSet
  rw [reject,Bare.ax,Bare.valid_translation H]
  exact ⟨fun v d => v (fun _ => Classical.arbitrary _) (fun _ => P) (fun _ => e)
    ((real_inductionOn ..).mpr d),fun z ρ η _ a => z ((real_inductionOn ρ η i).mp a)⟩

theorem finite {F : Set Formula} (f : F.Finite) (h : F ⊆ theory) :
    ∃ (U : Type) (V : Relation U) (_ : HeadData V), Schema.Models V F := by
  let S := F \ background
  have a : ∀ p : S, ∃ k, Tall (standard k) ∧ reject k = p.val := by
    intro p
    exact (h p.property.1).resolve_left p.property.2
  choose k b c using a
  letI : Finite S := f.sdiff
  obtain ⟨U,V,H,m,r⟩ := simultaneous (Set.finite_range k) (by rintro _ ⟨p,rfl⟩; exact b p)
  letI : Nonempty U := ⟨H.omega⟩
  refine ⟨U,V,H,fun p l => ?_⟩
  by_cases w : p ∈ background
  · exact (scene_iff H).mp m p w
  let q : S := ⟨p,l,w⟩
  have z := (reject_iff H (k q)).mpr (r _ ⟨q,rfl⟩)
  rw [c q] at z
  exact z

theorem compact : ∃ (U : Type) (_ : Nonempty U) (V : Relation U), Schema.Models V theory := by
  by_contra! h
  let bot := Formula.neg (.eq 0 0)
  have d := (Schema.proof pure (p:=bot) (by trivial)).mpr
    (by intro U i V m; exact (h U i V m).elim)
  obtain ⟨F,f,l,p⟩ := d.support
  obtain ⟨U,V,H,u⟩ := finite f l
  letI : Nonempty U := ⟨H.omega⟩
  have z := (Schema.proof (fun _ e => pure _ (l e)) (p:=bot) (by trivial)).mp p V u
  exact z (fun _ => H.omega) (fun _ _ => True) (fun _ => trivial) rfl

def Universal {U : Type} {V : Relation U} (H : HeadData V) :=
  Scene V H ∧ ∀ k, Tall (standard k) → ¬Claim H k

theorem universal : ∃ (U : Type) (V : Relation U) (H : HeadData V), Universal H := by
  obtain ⟨U,ne,V,h⟩ := compact
  have m : Schema.Models V Schema.Marked := fun p e => h p (.inl (.inl e))
  obtain ⟨M,_⟩ := (Bare.plus_models 1).mp (Schema.blocks m 0)
  let H := M.toHeadData
  exact ⟨U,V,H,(scene_iff H).mpr (fun p e => h p (.inl e)),
    fun k l => (reject_iff H k).mp (h _ (.inr ⟨k,l,rfl⟩))⟩

end R5KUB
