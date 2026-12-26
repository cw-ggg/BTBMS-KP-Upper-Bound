import R5UpperTruthFrame

/-! 固定外壳的语法对照。Build 不引用任何真值表。 -/
set_option autoImplicit false
namespace R5UpperTruth
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef Parse Truth Formula
variable {U : Type} {V : Relation U} {a d t n f : U} {p : Formula} {σ : ℕ → U}

inductive Build (V : Relation U) : U → (ℕ → U) → Formula → U → Prop where
  | eq {n σ i j f z} : Node V f n 0 z → Graph.Pair V z (σ i) (σ j) → Build V n σ (.eq i j) f
  | mem {n σ i j f z} : Node V f n 1 z → Graph.Pair V z (σ i) (σ j) → Build V n σ (bel i j) f
  | neg {n σ p x f} : Node V f n 2 x → Build V n σ p x → Build V n σ (.neg p) f
  | both {n σ p q x y z f} : Node V f n 3 z → Graph.Pair V z x y → Build V n σ p x →
      Build V n σ q y → Build V n σ (.and p q) f
  | ex {n σ i p x f m} : Node V f n 4 x → Check.Succ V n m → Build V m (update σ i n) p x →
      Build V n σ (.ex i p) f

variable (H : Core V)
include H

omit H in
theorem next_slots {m : U} (s : Check.Succ V n m) (u : ∀i, Mem V (σ i) n) (i j : ℕ) :
    Mem V (update σ i n j) m := by
  apply (s _).mpr
  by_cases h : j=i
  · subst j; simp
  rw [update_of_ne h]
  exact .inl (u _)

theorem build (m : Matrix false p) (fin : FiniteOrd V n) (σ : ℕ → U) : ∃f, Build V n σ p f := by
  induction m generalizing σ n with
  | eq i j =>
    obtain ⟨z,k⟩ := kp_pair H (σ i) (σ j)
    obtain ⟨f,e⟩ := kp_node_exists H n 0 z
    exact ⟨f,.eq e k⟩
  | mem i j =>
    obtain ⟨z,k⟩ := kp_pair H (σ i) (σ j)
    obtain ⟨f,e⟩ := kp_node_exists H n 1 z
    exact ⟨f,.mem e k⟩
  | neg _ ih =>
    obtain ⟨x,l⟩ := ih fin σ
    obtain ⟨f,e⟩ := kp_node_exists H n 2 x
    exact ⟨f,.neg e l⟩
  | both _ _ ih jh =>
    obtain ⟨x,l⟩ := ih fin σ
    obtain ⟨y,k⟩ := jh fin σ
    obtain ⟨z,h⟩ := kp_pair H x y
    obtain ⟨f,e⟩ := kp_node_exists H n 3 z
    exact ⟨f,.both e h l k⟩
  | exists' i _ _ ih =>
    obtain ⟨b,k,l⟩ := kp_finite_succ H fin
    obtain ⟨x,h⟩ := ih l (update σ i n)
    obtain ⟨f,e⟩ := kp_node_exists H n 4 x
    exact ⟨f,.ex e k h⟩
  | bd i j _ _ ih =>
    obtain ⟨b,k,l⟩ := kp_finite_succ H fin
    let τ := update σ i n
    obtain ⟨y,h⟩ := ih l τ
    obtain ⟨z,u⟩ := kp_pair H (τ i) (τ j)
    obtain ⟨x,v⟩ := kp_node_exists H b 1 z
    obtain ⟨w,s⟩ := kp_pair H x y
    obtain ⟨g,e⟩ := kp_node_exists H b 3 w
    obtain ⟨f,r⟩ := kp_node_exists H n 4 g
    exact ⟨f,.ex r k (.both e s (.mem v u) h)⟩

theorem interpret (row : RowTest V a d t) (b : Build V n σ p f) (fin : FiniteOrd V n)
    (u : ∀i, Mem V (σ i) n) : Interprets V a d t n p σ f := by
  induction b with
  | @eq n σ i j f z e k =>
    have wf := kp_well_atom H fin (.inl e) k (u i) (u j)
    refine ⟨wf,fun v l len ρ h => ?_⟩
    rw [row.2.2 _ _ _ ⟨l,len,wf⟩,kp_eval_iff H e]
    exact (atom_iff false k len (h i) (h j)).trans Subtype.val_inj
  | @mem n σ i j f z e k =>
    have wf := kp_well_atom H fin (.inr e) k (u i) (u j)
    refine ⟨wf,fun v l len ρ h => ?_⟩
    rw [row.2.2 _ _ _ ⟨l,len,wf⟩,kp_eval_iff H e]
    exact atom_iff true k len (h i) (h j)
  | neg e _ ih =>
    obtain ⟨w,k⟩ := ih fin u
    have wf := kp_well_not H fin e w
    refine ⟨wf,fun v l len ρ h => ?_⟩
    rw [row.2.2 _ _ _ ⟨l,len,wf⟩,kp_eval_iff H e]
    exact not_congr (k v l len ρ h)
  | both e g _ _ ih jh =>
    obtain ⟨w,k⟩ := ih fin u
    obtain ⟨s,r⟩ := jh fin u
    have wf := kp_well_and H fin e g w s
    refine ⟨wf,fun v l len ρ h => ?_⟩
    rw [row.2.2 _ _ _ ⟨l,len,wf⟩,kp_eval_iff H e]
    exact (conj_iff g).trans (and_congr (k v l len ρ h) (r v l len ρ h))
  | @ex n σ i p x f m e s _ ih =>
    obtain ⟨b,h,r⟩ := kp_finite_succ H fin
    have eq := H.ext b m fun z => (h z).trans (s z).symm
    subst b
    obtain ⟨w,k⟩ := ih r (next_slots s u i)
    have wf := kp_well_ex H fin e s w
    refine ⟨wf,fun v l len ρ h => ?_⟩
    rw [row.2.2 _ _ _ ⟨l,len,wf⟩,kp_eval_iff H e]
    change SomeValue V a d t x v ↔ ∃ y, EdgeCode.Sat (inner V a) p (update ρ i y)
    constructor
    · rintro ⟨y,b,my,mb,ap,tb⟩
      exact ⟨⟨y,my⟩,(k b mb (kp_push_length H row mb len s ap) _
        (h.kp_next H i ⟨y,my⟩ len ap)).mp tb⟩
    rintro ⟨y,hy⟩
    obtain ⟨b,mb,ap⟩ := row.1.2.2 v l y.val y.property
    exact ⟨y.val,b,y.property,mb,ap,(k b mb (kp_push_length H row mb len s ap) _
      (h.kp_next H i y len ap)).mpr hy⟩

end R5UpperTruth
