import R5TruthSchemeBuild
import R5TranslatePoolAtom

/-! `Shift` 有一阶定义。证书本身可无界量化，只有归纳用到该定义。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5TranslateShifts
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open BoundedDef Parse R5TruthScheme R5TranslatePool R5AdmissibleModel
variable {U X : Type} {V : Relation U} {Γ : Set (X → U)}

theorem someFO {P : X → U → Prop} (d : FO V (up Γ id) (fun z => P z.1 z.2)) :
    FO V Γ (fun x => ∃y, P x y) := FO.some d

theorem allFO {P : X → U → Prop} (d : FO V (up Γ id) (fun z => P z.1 z.2)) :
    FO V Γ (fun x => ∀y, P x y) := FO.all d

theorem orFO {P Q : X → Prop} (p : FO V Γ P) (q : FO V Γ Q) :
    FO V Γ (fun x => P x ∨ Q x) := (p.neg.both q.neg).neg.congr fun _ => by tauto

variable [Nonempty U] {h b r n m f g : X → U}

theorem nodeDef (H : Core V) (t : ℕ) (a : Term Γ f) (c : Term Γ n) (d : Term Γ g) :
    Def V Γ (fun z => Node V (f z) (n z) t (g z)) := by
  obtain ⟨j,l⟩ := H.numeral_exists t
  have k : Def V Γ (fun z => ∃s, Mem V s (f z) ∧ ∃u, Mem V u s ∧ Graph.Pair V (f z) (n z) u ∧
      Graph.Pair V u j (g z)) := by kp_form
  apply k.congr
  intro z
  constructor
  · rintro ⟨_,_,u,_,p,q⟩; exact ⟨u,j,p,q,l⟩
  rintro ⟨u,y,p,q,o⟩
  obtain rfl := numeral_eq H l o
  obtain ⟨s,v,w⟩ := p.coords.mpr (.inr rfl)
  exact ⟨s,v,u,w,p,q⟩

/-- `pool` 使良构性等价于池成员和有界的元数检验。 -/
structure SyntaxPool (V : Relation U) (d : U) : Prop where
  iff : ∀p i, Well V p i ↔ Mem V p d ∧ Ar V p i

theorem syntaxPool {L : Layer V} {d : Obj V} (p : Pool L d) : SyntaxPool (inL V) d where
  iff := by
    intro f n
    constructor
    · exact fun w => ⟨(p.child w).1,ar w⟩
    rintro ⟨a,_,_,u,_,q⟩
    exact Parse.Child.well ⟨a,u,q⟩ p.tree

variable {d : U}
theorem wellDef (a : SyntaxPool V d) (p : Term Γ f) (l : Term Γ n) :
    Def V Γ (fun z => Well V (f z) (n z)) := by
  simp only [a.iff,Ar]; kp_form

def Cases (V : Relation U) (h b r f g n m : U) :=
  (∃p q i j k l, ((Node V f n 0 p ∧ Node V g m 0 q) ∨ (Node V f n 1 p ∧ Node V g m 1 q)) ∧
    Graph.Pair V p i j ∧ Graph.Pair V q k l ∧ Mem V i n ∧ Mem V j n ∧ Mem V k m ∧ Mem V l m ∧
    Slot V h i k ∧ Slot V h j l) ∨
  (∃p q, Node V f n 2 p ∧ Node V g m 2 q ∧ Link V b r p q ∧ Well V p n ∧ Well V q m) ∨
  (∃p q i j k l, Node V f n 3 p ∧ Node V g m 3 q ∧ Graph.Pair V p i j ∧ Graph.Pair V q k l ∧
    Link V b r i k ∧ Link V b r j l ∧ Well V i n ∧ Well V j n ∧ Well V k m ∧ Well V l m) ∨
  (∃p q i j, Node V f n 4 p ∧ Node V g m 4 q ∧ Check.Succ V n i ∧ Check.Succ V m j ∧
    Slot V h n m ∧ Link V b r p q ∧ Well V p i ∧ Well V q j)

omit [Nonempty U] in
theorem step_iff {h b r f g n m : U} : Step V h b r f g n m ↔ Cases V h b r f g n m := by
  constructor
  · intro e
    cases e with
    | atom c a b p q i j k l u v =>
      refine .inl ⟨_,_,_,_,_,_,?_,p,q,i,j,k,l,u,v⟩
      cases c
      · exact .inl ⟨a,b⟩
      exact .inr ⟨a,b⟩
    | neg a b l p q => exact .inr (.inl ⟨_,_,a,b,l,p,q⟩)
    | conj a b p q u v i j k l => exact .inr (.inr (.inl ⟨_,_,_,_,_,_,a,b,p,q,u,v,i,j,k,l⟩))
    | ex a b s t e l p q => exact .inr (.inr (.inr ⟨_,_,_,_,a,b,s,t,e,l,p,q⟩))
  rintro (⟨_,_,_,_,_,_,t,p,q,i,j,k,l,u,v⟩|⟨_,_,a,b,l,p,q⟩|
    ⟨_,_,_,_,_,_,a,b,p,q,u,v,i,j,k,l⟩|⟨_,_,_,_,a,b,s,t,e,l,p,q⟩)
  · rcases t with ⟨a,b⟩|⟨a,b⟩
    · exact .atom false a b p q i j k l u v
    exact .atom true a b p q i j k l u v
  · exact .neg a b l p q
  · exact .conj a b p q u v i j k l
  exact .ex a b s t e l p q

theorem stepFO (H : Core V) (a : SyntaxPool V d) (u : Term Γ h) (v : Term Γ b)
    (w : Term Γ r) (p : Term Γ f) (q : Term Γ g) (s : Term Γ n) (t : Term Γ m) :
    FO V Γ (fun z => Step V (h z) (b z) (r z) (f z) (g z) (n z) (m z)) := by
  simp only [step_iff,Cases,Slot,Link]
  apply orFO
  · iterate 6 apply someFO
    apply FO.small
    kp_form
    all_goals apply nodeDef H <;> kp_form
  apply orFO
  · iterate 2 apply someFO
    apply FO.small
    kp_form
    all_goals first | apply nodeDef H <;> kp_form | apply wellDef a <;> kp_form
  apply orFO
  · iterate 6 apply someFO
    apply FO.small
    kp_form
    all_goals first | apply nodeDef H <;> kp_form | apply wellDef a <;> kp_form
  iterate 4 apply someFO
  apply FO.small
  kp_form
  all_goals first | apply nodeDef H <;> kp_form | apply wellDef a <;> kp_form

theorem shiftFO (H : Core V) (a : SyntaxPool V d) (u : Term Γ h) (p : Term Γ f) (q : Term Γ g) :
    FO V Γ (fun z => Shift V (h z) (f z) (g z)) := by
  unfold R5TruthScheme.Shift Link
  apply someFO
  apply someFO
  apply FO.both (.small (by kp_form))
  apply allFO
  apply allFO
  apply FO.imp (.small (by kp_form))
  apply someFO
  apply someFO
  apply FO.both (.small (wellDef a (by kp_form) (by kp_form)))
  apply FO.both (.small (wellDef a (by kp_form) (by kp_form)))
  apply stepFO H a <;> kp_form

end R5TranslateShifts
