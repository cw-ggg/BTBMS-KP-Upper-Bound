import R5KOmegaOneHull

/-! 遗传 Ω 小域上的纯隶属真值。归纳的相对化沿用 KPLevels.ClassInduct 的槽约定。 -/
set_option autoImplicit false
noncomputable section
namespace R5KOmegaOneRule
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Formula Function BoundedDef EdgeCode
open R4Logic (NumberSet)
variable {U X : Type} {V : Relation U} {A a w b g d t f m h x y : U}
  {Γ : Set (X → U)} {p : Formula} {f0 : X → U}

abbrev D (V : Relation U) (A : U) := {x // Hered V A x}
def innerH (V : Relation U) (A : U) : Relation (D V A) := fun r x y => V r x.val y.val

theorem absolute (e : Matrix true p) {σ : ℕ → D V A} {ρ : ℕ → U}
    (l : ∀ i, (σ i).val = ρ i) (ζ : ℕ → D V A → Prop) :
    p.Real (innerH V A) (fun _ => True) σ ζ ↔ Sat V p ρ := by
  apply e.absolute (⟨Subtype.val,Subtype.val_injective⟩ : D V A ↪ U) (fun _ _ => Iff.rfl) _ l
  exact fun a b j => ⟨⟨b,a.property.down j⟩,rfl⟩

theorem onto_abs (a b f : D V A) :
    Graph.Surj (innerH V A) f a b ↔ Graph.Surj V f.val a.val b.val := by
  let σ := update (update (fun _ : ℕ => a) 1 b) 2 f
  have l := absolute R4Logic.Small.surjection.mat (σ := σ) (ρ := Subtype.val ∘ σ)
    (fun _ => rfl) (fun _ _ => False)
  simpa only [Sat,R4Logic.Small.spec,comp_apply,σ,update_self,update_of_ne (by decide : (0:ℕ) ≠ 1),
    update_of_ne (by decide : (1:ℕ) ≠ 2),update_of_ne (by decide : (0:ℕ) ≠ 2)] using l

def relative (V : Relation U) (A : U) (σ : ℕ → U) : Formula → Prop := fun p =>
  Formula.rec (motive := fun _ => (ℕ → U) → Prop)
    (fun i j τ => τ i = τ j)
    (fun _ i j τ => Mem V (τ i) (τ j))
    (fun _ _ _ => False)
    (fun _ r τ => ¬r τ)
    (fun _ _ r s τ => r τ ∧ s τ)
    (fun i _ r τ => ∃ y, Hered V A y ∧ r (update τ i y))
    (fun _ _ _ _ => False) p σ

theorem class_eval {p : Formula} (m : Matrix false p) (σ : ℕ → D V A) :
    relative V A (fun i => (σ i).val) p ↔ Sat (innerH V A) p σ := by
  have ext (σ : ℕ → D V A) (i) (x : D V A) :
      (fun j => (update σ i x j).val)=update (fun j => (σ j).val) i x.val := by
    funext j
    by_cases e : j=i <;> simp [e]
  have go {q : Formula} (i) (σ : ℕ → D V A)
      (h : ∀τ : ℕ → D V A, relative V A (fun i => (τ i).val) q ↔ Sat (innerH V A) q τ) :
      relative V A (fun i => (σ i).val) (.ex i q) ↔ Sat (innerH V A) (.ex i q) σ := by
    constructor
    · rintro ⟨x,u,m⟩
      exact ⟨⟨x,u⟩,(h _).mp (by rw [ext];exact m)⟩
    rintro ⟨x,m⟩
    exact ⟨x.val,x.property,by rw [←ext];exact (h _).mpr m⟩
  induction m generalizing σ with
  | eq => exact Subtype.val_inj
  | mem => rfl
  | neg _ ih => exact not_congr (ih σ)
  | both _ _ ih jh => exact and_congr (ih _) (jh _)
  | exists' i _ _ ih => exact go i σ ih
  | @bd p i j _ _ ih =>
    exact go (q:=(bel i j).and p) i σ (fun τ => and_congr Iff.rfl (ih τ))

namespace Frame
variable (H : Frame V w A) [Nonempty U]
include H

theorem read_H (v : Term Γ f0) : E1 V Γ (fun z => Hered V A (f0 z)) :=
  ⟨_,check_HCert (.const _) (v.fst id) (.snd _ _),fun _ => H.kp.hered_iff⟩

include H

theorem fo_eval {p : Formula} (m : Matrix false p) {σ : ℕ → X → U}
    (e : ∀i, Term Γ (σ i)) : FO V Γ (fun z => relative V A (fun i => σ i z) p) := by
  have fixed {X : Type} {Γ : Set (X → U)} {σ : ℕ → X → U}
      (e : ∀i, Term Γ (σ i)) (i j : ℕ) :
      Term (up Γ id) (fun z : X × U => update (fun k => σ k z.1) i z.2 j) := by
    by_cases h : j=i
    · subst j;simp only [update_self];exact .snd _ _
    simp only [update_of_ne h];exact (e _).fst _
  induction m generalizing X with
  | eq i j => exact .small (Def.eq (e i) (e j))
  | mem i j => exact .small (Def.mem (e i) (e j))
  | neg _ ih => exact .neg (ih e)
  | both _ _ ih jh => exact .both (ih e) (jh e)
  | exists' i _ _ ih =>
    simp only [relative]
    apply foSome
    exact (H.read_H (.snd _ _)).first.both (ih (fixed e i))
  | @bd p i j _ _ ih =>
    simp only [bounded,bel,relative]
    apply foSome
    exact (H.read_H (.snd _ _)).first.both
      ((FO.small (Def.mem (fixed e i i) (fixed e i j))).both (ih (fixed e i)))

theorem class_induction {P : D V A → Prop} (d : FO (innerH V A) {id} P)
    (s : ∀x, (∀y, Mem (innerH V A) y x → P y) → P x) : ∀x, P x := by
  letI : Nonempty (D V A) := ⟨⟨w,H.natural⟩⟩
  obtain ⟨p,m,_,σ,t⟩ := induction_slots d
  let ρ := fun i => (σ i).val
  let R := fun x => relative V A (update ρ 0 x) p
  have k : FO V {id} R := by
    apply H.fo_eval m (σ:=fun i x => update ρ 0 x i)
    intro i
    by_cases e : i=0
    · subst i;simp only [update_self];exact ident
    simp only [update_of_ne e];exact .const _
  have e (x : D V A) : R x.val ↔ P x := by
    have r : (fun i => (update σ 0 x i).val)=update ρ 0 x.val := by
      funext j
      by_cases h : j=0 <;> simp [ρ,h]
    unfold R
    rw [←r]
    exact (class_eval m _).trans (t x)
  have h : ∀x, Hered V A x → R x := by
    refine H.kp.induction ((H.read_H ident).first.imp k) ?_
    intro x ih u
    exact (e ⟨x,u⟩).mpr (s _ (fun y m => (e y).mp (ih y.val m y.property)))
  exact fun x => (e x).mp (h _ x.property)

theorem separation (m : Matrix true p) (σ : ℕ → D V A) (ζ : ℕ → D V A → Prop) :
    ∃ b, ∀ x, Mem (innerH V A) x b ↔ Mem (innerH V A) x (σ 1) ∧
      p.Real (innerH V A) (fun _ => True) (update σ 0 x) ζ := by
  let ρ := Subtype.val ∘ σ
  let P := fun x => Sat V p (update ρ 0 x)
  have d : Def V {id} P := by
    apply Def.apply m (e := fun i x => update ρ 0 x i)
    intro i; by_cases l : i = 0
    · subst i; simp only [update_self]; exact ident
    simp only [update_of_ne l]; exact .const _
  obtain ⟨b,k⟩ := H.kp.separate (σ 1).val d
  obtain ⟨t,f,s,v,q⟩ := (σ 1).property
  have h := H.sub s q (x := b) (fun _ e => s _ v _ ((k _).mp e).1)
  refine ⟨⟨b,h⟩,fun x => (k x.val).trans (and_congr Iff.rfl ?_)⟩
  symm; apply absolute m _ ζ
  intro i; by_cases l : i = 0 <;> simp [ρ,l]

theorem sum (u : Hered V A x) : ∃ z, Hered V A z ∧ SumOf V x z := by
  obtain ⟨z,e⟩ := H.kp.get_sum x
  obtain ⟨t,f,s,v,q⟩ := u
  refine ⟨z,H.sub s q ?_,e⟩
  intro j l
  obtain ⟨y,k,m⟩ := e.2 _ l
  exact s _ (s _ v _ k) _ m

def natObj : D V A := ⟨w,H.natural⟩
def topObj : D V A := ⟨A,H.large⟩

-- 对应 KPLevels.InnerKP、ClassCollect 的传递子域论证。
omit H [Nonempty U] in
theorem class_inductive (a : D V A) : Head.Inductive (innerH V A) a ↔ Head.Inductive V a.val := by
  constructor
  · rintro ⟨⟨x,m,e⟩,s⟩
    refine ⟨⟨x.val,m,fun y l => e ⟨y,x.property.down l⟩ l⟩,?_⟩
    intro x l
    let u : D V A := ⟨x,a.property.down l⟩
    obtain ⟨y,h,p⟩ := s u l
    refine ⟨y.val,h,fun z => ⟨?_,?_⟩⟩
    · intro k
      exact ((p ⟨z,y.property.down k⟩).mp k).imp id (congrArg Subtype.val)
    rintro (k|rfl)
    · exact (p ⟨_,u.property.down k⟩).mpr (.inl k)
    exact (p u).mpr (.inr rfl)
  rintro ⟨⟨x,m,e⟩,s⟩
  refine ⟨⟨⟨x,a.property.down m⟩,m,fun y => e y.val⟩,?_⟩
  intro x l
  obtain ⟨y,h,p⟩ := s x.val l
  exact ⟨⟨y,a.property.down h⟩,h,fun z =>
    (p z.val).trans (or_congr Iff.rfl Subtype.val_inj)⟩

theorem same_numbers : Head.Omega (innerH V A) H.natObj :=
  ⟨(class_inductive _).mpr H.least.1,
    fun a e x k => H.least.2 a.val ((class_inductive a).mp e) x.val k⟩

omit H [Nonempty U] in
theorem transitive (x : D V A) : Head.Trans (innerH V A) x ↔ Head.Trans V x.val := by
  constructor
  · intro h y m z l
    exact h ⟨y,x.property.down m⟩ m ⟨z,(x.property.down m).down l⟩ l
  exact fun h y m z l => h y.val m z.val l

omit H [Nonempty U] in
theorem same_ord (x : D V A) : Head.Ord (innerH V A) x ↔ Head.Ord V x.val := by
  apply and_congr (transitive x)
  constructor
  · intro h y m
    let v : D V A := ⟨y,x.property.down m⟩
    exact (transitive v).mp (h v m)
  exact fun h y m => (transitive y).mpr (h _ m)

theorem class_basic : ∀p, Basic true p → Valid (innerH V A) (fun _ => True) p := by
  intro p q σ ζ _
  cases q with
  | ext =>
    simp (disch:=decide) only [extensional,real_imp,real_all,real_iffF,Real,bel,
      update_self,update_of_ne]
    intro e
    apply Subtype.ext
    apply H.kp.facts.ext
    intro t
    by_cases m : Hered V A t
    · exact e ⟨t,m⟩
    exact iff_of_false (fun l => m ((σ 0).property.down l))
      (fun l => m ((σ 1).property.down l))
  | empty =>
    simp (disch:=decide) only [emptyAx,Real,real_all,update_self,update_of_ne]
    obtain ⟨x,k,v⟩ := H.least.1.1
    exact ⟨⟨x,H.natObj.property.down k⟩,fun y => v y.val⟩
  | pair =>
    simp (disch:=decide) only [pairAx,Real,real_all,real_iffF,real_alt,bel,update_self,update_of_ne]
    obtain ⟨x,h⟩ := H.kp.facts.double (σ 0).val (σ 1).val
    have k := H.double h (σ 0).property (σ 1).property
    exact ⟨⟨x,k⟩,fun y => (h y.val).trans (or_congr Subtype.val_inj Subtype.val_inj)⟩
  | union =>
    simp (disch:=decide) only [unionAx,Real,real_all,real_iffF,bounded,bel,update_self,update_of_ne]
    obtain ⟨x,k,h⟩ := H.sum (σ 0).property
    refine ⟨⟨x,k⟩,fun y => ?_⟩
    constructor
    · intro l
      obtain ⟨t,m,n⟩ := h.2 _ l
      exact ⟨⟨t,(σ 0).property.down m⟩,m,n⟩
    rintro ⟨t,m,n⟩
    exact h.1 _ m _ n
  | infinity =>
    refine ⟨H.natObj,(Head.inductive_real 0 (by decide) (by decide)).mpr ?_⟩
    rw [update_self]
    exact H.same_numbers.1
  | reg =>
    simp (disch:=decide) only [regAx,real_imp,real_all,Real,update_self,update_of_ne]
    rintro ⟨x,h⟩
    obtain ⟨y,m,l⟩ := H.kp.facts.regular (σ 0).val ⟨x.val,h⟩
    exact ⟨⟨y,(σ 0).property.down m⟩,m,fun t => l t.val⟩
  | sep m f => exact (real_select f).mpr (H.separation m σ ζ)

theorem class_collect {P : D V A × D V A → Prop}
    (d : Def (innerH V A) (up {id} id) P) (a : D V A) : Collected (innerH V A) a P := by
  letI : Nonempty (D V A) := ⟨a⟩
  obtain ⟨p,m,_,ρ,_,k⟩ := collection_slots d a
  let σ := fun i => (ρ i).val
  let R := fun x y => Sat V p (update (update σ 0 x) 1 y)
  have e (x y : D V A) : R x.val y.val ↔ P (x,y) := by
    refine Iff.trans ?_ (k x y)
    symm
    apply absolute m
    intro i
    by_cases f : i=1
    · subst i;simp
    by_cases h : i=0 <;> simp [σ,f,h]
  have test : Def V (up {id} id) (fun z : U × U => R z.1 z.2) := by
    apply Def.apply m (e:=fun i (z : U × U) => update (update σ 0 z.1) 1 z.2 i)
    intro i
    by_cases h : i=1
    · subst i;simp only [update_self];exact .snd _ _
    simp only [update_of_ne h]
    by_cases f : i=0
    · subst i;simp only [update_self];exact ident.fst _
    simp only [update_of_ne f];exact .const _
  intro h
  have v : ∀x, Mem V x a.val → ∃y, Hered V A y ∧ R x y := by
    intro x l
    let q : D V A := ⟨x,a.property.down l⟩
    obtain ⟨y,t⟩ := h q l
    exact ⟨y.val,y.property,(e q y).mpr t⟩
  obtain ⟨b,f,l⟩ := H.gather a.property test v
  refine ⟨⟨b,f⟩,?_⟩
  intro x u
  obtain ⟨y,t,w⟩ := l x.val u
  exact ⟨⟨y,f.down t⟩,t,(e _ _).mp w⟩

theorem class_kp : KP (innerH V A) :=
  ⟨H.class_basic,fun p a => H.class_collect p a,fun p => H.class_induction p⟩

theorem small_iff (a b : D V A) :
    Small (innerH V A) a b ↔ Small V a.val b.val := by
  apply or_congr
  · exact ⟨fun p _ l => p ⟨_,a.property.down l⟩ l,fun p y => p y.val⟩
  constructor
  · rintro ⟨g,k⟩; exact ⟨g.val,(onto_abs b a g).mp k⟩
  rintro ⟨g,k⟩
  exact ⟨⟨g,H.map b.property a.property k⟩,(onto_abs _ _ _).mpr k⟩

theorem class_first : FirstUncountable (innerH V A) H.topObj H.natObj := by
  letI : Nonempty (D V A) := ⟨H.natObj⟩
  apply (H.class_kp.w1_iff H.same_numbers _).mp
  have l := (H.kp.w1_iff H.least _).mpr H.first
  exact ⟨(same_ord _).mpr l.1,fun v => l.2.1 ((H.small_iff _ _).mp v),
    fun i m => (H.small_iff _ _).mpr (l.2.2 i.val m)⟩

theorem class_cover : Covers (innerH V A) H.topObj := fun a =>
  (H.small_iff a _).mpr ((H.kp.small_iff H.first.1 _).mpr a.property.counted)

end Frame

theorem of_frame [Nonempty U] (M : KP V) (n : Head.Omega V w) (q : FirstUncountable V A w)
    (s : Covers V A) : Schema.Models V theory := by
  have r : NumberSet V w := by
    refine ⟨n.1.1,n.1.2,?_⟩
    intro x h
    rcases ((M.omega_iff n x).mp h).2.1 with e|⟨i,t,u⟩
    · exact .inl e
    exact .inr ⟨i,(M.omega_ord n).1 _ h _ t,u⟩
  have e := R4Logic.Source.of_kp M
  intro p h
  cases h with
  | ext => exact e _ R4Logic.Source.Base.ext
  | pair => exact e _ R4Logic.Source.Base.pair
  | union => exact e _ R4Logic.Source.Base.union
  | sep m f => exact e _ (R4Logic.Source.Base.separate m f)
  | induct m f => exact e _ (R4Logic.Source.Base.induction m f)
  | collect m f =>
    intro ρ η l; rw [gather,real_imp]; exact fun _ => e _ (R4Logic.Source.Base.collect m f) ρ η l
  | top => exact fun _ _ _ => marker_real.mpr ⟨A,⟨w,r,(M.w1_iff n _).mpr q⟩,s⟩

theorem Frame.restricted [Nonempty U] (H : Frame V w A) : Schema.Models (innerH V A) theory := by
  letI : Nonempty (D V A) := ⟨H.natObj⟩
  exact of_frame H.class_kp H.same_numbers H.class_first H.class_cover

end R5KOmegaOneRule
