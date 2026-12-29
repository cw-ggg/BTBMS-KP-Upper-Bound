import R5KUniformSourceStage

/-! 从固定分枝集生成良基树，取外延商。每个对象的成员都可重新编号为该集的子集。 -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace R5KUniformSource.Model
open Ordinal Function R5KRootReview R4Logic GapStudy.Separation
open OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin OneY.PairPTO.ACA.Second

abbrev Z := ZFSet.{0}
abbrev Ω := (omega 1 : Ordinal.{0})
inductive Label where
  | ord (i : Ω.ToType)
  | bit (b : Bool)
  | pair (i j : Label)
inductive Term where
  | node (s : Set Label) (f : s → Term)

def val : Term → Z := Term.rec (fun _ _ t => ZFSet.range t)
abbrev U := Shrink.{0} (Set.range val)
def el (u : U) := (equivShrink.{0} (Set.range val)).symm u |>.val
def mk (t : Term) : U := equivShrink.{0} (Set.range val) ⟨val t,t,rfl⟩
@[simp] theorem el_mk (t : Term) : el (mk t) = val t := by simp [el,mk]
theorem inj : Injective el := Subtype.val_injective.comp (equivShrink.{0} (Set.range val)).symm.injective
theorem coded (u : U) : ∃ t, val t = el u := ((equivShrink.{0} (Set.range val)).symm u).property

def V : Relation U := fun _ x y => el x ∈ el y
abbrev Members (u : U) := {x // Mem V x u}

theorem down {z : Z} {u : U} (h : z ∈ el u) : ∃ x : U, el x = z := by
  obtain ⟨⟨s,f⟩,e⟩ := coded u
  rw [← e] at h
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp (show z ∈ ZFSet.range (fun i => val (f i)) from h)
  exact ⟨mk (f i),el_mk _⟩

def slot (u : U) : Members u ↪ Label := by
  let t := (coded u).choose
  have e : val t = el u := (coded u).choose_spec
  generalize t = r at e
  cases r with
  | node s f =>
    have q (x : Members u) : ∃ i : s, val (f i) = el x.val := by
      apply ZFSet.mem_range.mp
      change el x.val ∈ val (.node s f)
      rw [e]; exact x.property
    refine ⟨fun x => (q x).choose.val,fun x y h => ?_⟩
    have eq : (q x).choose = (q y).choose := Subtype.ext h
    exact Subtype.ext (inj ((q x).choose_spec.symm.trans (eq.symm ▸ (q y).choose_spec)))

theorem span {I : Type} (i : I ↪ Label) (f : I → U) : ∃ u, ∀ z, z ∈ el u ↔ ∃ a, el (f a) = z := by
  let g := Set.rangeSplitting i
  let t := Term.node (Set.range i) (fun x => (coded (f (g x))).choose)
  refine ⟨mk t,fun z => ?_⟩
  rw [el_mk]
  change z ∈ ZFSet.range (fun x : Set.range i => val (coded (f (g x))).choose) ↔ _
  rw [ZFSet.mem_range]
  simp only [(coded _).choose_spec]
  constructor
  · exact fun ⟨x,h⟩ => ⟨g x,h⟩
  rintro ⟨a,rfl⟩
  let x : Set.range i := ⟨i a,a,rfl⟩
  have u : g x = a := i.injective (Set.apply_rangeSplitting i x)
  exact ⟨x,by rw [u]⟩

theorem image {I : Type} (i : I ↪ Label) (f : I → U) : ∃ u, ∀ y, Mem V y u ↔ ∃ a, f a = y := by
  obtain ⟨u,h⟩ := span i f
  exact ⟨u,fun y => (h (el y)).trans (exists_congr fun _ => inj.eq_iff)⟩

theorem separate (x : U) (p : U → Prop) : ∃ z, ∀ y, Mem V y z ↔ Mem V y x ∧ p y := by
  let I := {a : Members x // p a.val}
  obtain ⟨z,h⟩ := image ((Embedding.subtype (fun a : Members x => p a.val)).trans (slot x))
    (fun i : I => i.val.val)
  refine ⟨z,fun y => (h y).trans ?_⟩
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨i.val.property,i.property⟩
  exact fun ⟨a,b⟩ => ⟨⟨⟨y,a⟩,b⟩,rfl⟩

theorem collect (x : U) {p : U → U → Prop} (tot : ∀ i, Mem V i x → ∃ j, p i j) :
    ∃ z, ∀ i, Mem V i x → ∃ j, Mem V j z ∧ p i j := by
  choose f h using fun i : Members x => tot _ i.property
  obtain ⟨z,t⟩ := image (slot x) f
  exact ⟨z,fun i m => ⟨_,(t _).mpr ⟨⟨i,m⟩,rfl⟩,h ⟨i,m⟩⟩⟩

theorem pairs (x y : U) : ∃ z, Graph.Double V z x y := by
  obtain ⟨z,h⟩ := image (I:=Bool) ⟨Label.bit,fun _ _ e => Label.bit.inj e⟩ (fun b => if b then y else x)
  refine ⟨z,fun a => (h a).trans ?_⟩
  simp [eq_comm]

theorem join (x : U) : ∃ z, ∀ y, Mem V y z ↔ ∃ t, Mem V t x ∧ Mem V y t := by
  let I := Σ a : Members x, Members a.val
  let f : I → Label := fun t => .pair (slot x t.1) (slot t.1.val t.2)
  have i : Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    obtain ⟨l,r⟩ := Label.pair.inj e
    have t : a = c := (slot _).injective l
    subst c
    rw [show b = d from (slot _).injective r]
  obtain ⟨z,h⟩ := image ⟨f,i⟩ (fun t => t.2.val)
  refine ⟨z,fun y => (h y).trans ?_⟩
  constructor
  · rintro ⟨⟨a,b⟩,rfl⟩; exact ⟨_,a.property,b.property⟩
  exact fun ⟨t,m,k⟩ => ⟨⟨⟨t,m⟩,⟨y,k⟩⟩,rfl⟩

theorem ext {x y : U} (e : ∀ t, Mem V t x ↔ Mem V t y) : x = y := by
  apply inj; apply ZFSet.ext; intro z
  constructor
  · intro h; obtain ⟨t,rfl⟩ := down h; exact (e _).mp h
  intro h; obtain ⟨t,rfl⟩ := down h; exact (e _).mpr h

theorem models : Schema.Models V Source.theory := by
  intro p b τ η _
  change Source.Base p at b
  cases b with
  | ext => exact (Small.spec _).mpr fun h => ext h
  | pair =>
    obtain ⟨z,e⟩ := pairs (τ 0) (τ 1)
    exact ⟨z,by simpa [Small.spec] using e⟩
  | union =>
    obtain ⟨z,e⟩ := join (τ 0)
    exact ⟨z,by simpa [Small.spec] using e⟩
  | separate _ f =>
    rw [Source.sep_real f,real_select f]
    exact separate _ _
  | induction m f =>
    rw [Schema.foundation_real m f]
    exact fun step x => (show WellFounded (Mem V) from ZFSet.mem_wf.onFun (f:=el)).induction x step
  | collect m f =>
    rw [Schema.collect_real m f]
    exact fun t => collect _ (p:=fun i j => EdgeCode.Sat V _ (update (update τ 0 i) 1 j)) t


theorem ordExists (α : Ordinal.{0}) (h : α ≤ Ω) : ∃ x, el x = α.toZFSet := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    let I := {i : Ω.ToType // typein ((· < ·) : Ω.ToType → Ω.ToType → Prop) i < α}
    choose f e using fun i : I => ih _ i.property (i.property.le.trans h)
    obtain ⟨u,t⟩ := span (I:=I) ⟨fun i => Label.ord i.val,
      fun _ _ l => Subtype.ext (Label.ord.inj l)⟩ f
    refine ⟨u,ZFSet.ext fun z => (t z).trans (Iff.trans ?_ mem_toZFSet_iff.symm)⟩
    constructor
    · rintro ⟨i,rfl⟩; exact ⟨_,i.property,(e i).symm⟩
    rintro ⟨β,l,rfl⟩
    obtain ⟨i,rfl⟩ := typein_surj ((· < ·) : Ω.ToType → Ω.ToType → Prop)
      ((l.trans_le h).trans_eq (type_toType _).symm)
    exact ⟨⟨i,l⟩,e _⟩
end R5KUniformSource.Model
