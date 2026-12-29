import R5KFairOrdinalHull
set_option autoImplicit false
noncomputable section
namespace R5KFairOrdinal
open Function R5KFairCompile R5KLogic R5KLowerGap
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KFairRegular (Columns)
open R5KFairFamilies (Ready)
open R5KLowerRestart.FairRun (X)

abbrev U := ℕ

def enumD : U ≃ D := by
  letI : Countable D := (Set.countable_range val).to_subtype
  letI := Encodable.ofCountable D
  letI := Infinite.of_injective (fun i => (⟨num i,(nat_fine i).known⟩ : D))
    (fun _ _ e => block_inj ∅ (congrArg Subtype.val e))
  letI := Denumerable.ofEncodableOfInfinite D
  exact (Denumerable.eqv D).symm

def base : D := ⟨small,(high_fine 0).known⟩
def peak : D := ⟨large,.intro .top rfl⟩
open scoped Classical in
def e0 := enumD.trans (Equiv.swap (enumD 0) base)
open scoped Classical in
def tableD := e0.trans (Equiv.swap (e0 1) peak)

def dec (i : U) := (tableD i).val

theorem inj : Injective dec := Subtype.val_injective.comp tableD.injective

theorem decode (x : U) : Fine (dec x) := fine (tableD x).property

@[simp] theorem dec_zero : dec 0 = small := by
  classical
  have e : e0 0 = base := Equiv.swap_apply_left _ _
  have t : e0 0 ≠ peak := by rw [e]; exact fun h => large_ne (congrArg Subtype.val h)
  unfold dec tableD; rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (e0.injective.ne (by decide)) t,e]; rfl

@[simp] theorem dec_one : dec 1 = large := by
  classical
  unfold dec tableD; rw [Equiv.trans_apply,Equiv.swap_apply_left]; rfl

def code {z : Z} (h : Fine z) := tableD.symm ⟨_,h.known⟩
@[simp] theorem dec_code {z : Z} (h : Fine z) : dec (code h) = z := by
  unfold dec code; rw [Equiv.apply_symm_apply]

def V : Relation U := fun _ x y => dec x ∈ dec y
abbrev Real (σ : ℕ → U) (p : Formula) := p.Real V (fun _ => True) σ (fun _ _ => False)

variable {x y z : U} {p : Formula}
theorem down {u : Z} (m : u ∈ dec x) : ∃ t, dec t = u := ⟨_,dec_code ((decode x).down m)⟩

theorem wf : WellFounded (Mem V) := ZFSet.mem_wf.onFun (f := dec)

theorem ext (h : ∀ t, Mem V t x ↔ Mem V t y) : x = y := by
  apply inj; apply ZFSet.ext; intro u
  constructor
  · intro m; obtain ⟨t,rfl⟩ := down m; exact (h t).mp m
  intro m; obtain ⟨t,rfl⟩ := down m; exact (h t).mpr m

theorem double_iff : Graph.Double V z x y ↔ dec z = {dec x,dec y} := by
  constructor
  · intro h; apply ZFSet.ext; intro u; rw [ZFSet.mem_pair]
    constructor
    · intro m; obtain ⟨i,rfl⟩ := down m; exact ((h _).mp m).imp (congrArg dec) (congrArg dec)
    rintro (rfl|rfl)
    · exact (h x).mpr (.inl rfl)
    exact (h y).mpr (.inr rfl)
  intro h t; simp only [Mem,V,h,ZFSet.mem_pair,inj.eq_iff]

theorem pair (x y : U) : ∃ z, Graph.Double V z x y :=
  ⟨_,double_iff.mpr (dec_code ((decode x).two (decode y)))⟩

theorem pair_iff : Graph.Pair V z x y ↔ dec z = ZFSet.pair (dec x) (dec y) := by
  have a : ({dec x,dec x} : Z) = {dec x} := by ext; simp
  constructor
  · rintro ⟨s,d,j,k,h⟩; rw [double_iff.mp h,double_iff.mp j,double_iff.mp k,a,ZFSet.pair]
  intro h
  obtain ⟨s,j⟩ := pair x x; obtain ⟨d,k⟩ := pair x y
  exact ⟨s,d,j,k,double_iff.mpr (by rw [double_iff.mp j,double_iff.mp k,a,h,ZFSet.pair])⟩

theorem entry_iff : Graph.Entry V z x y ↔ ZFSet.pair (dec x) (dec y) ∈ dec z := by
  constructor
  · rintro ⟨s,m,j⟩; rw [← pair_iff.mp j]; exact m
  intro h; obtain ⟨s,e⟩ := down h
  exact ⟨s,show dec s ∈ dec z by rwa [e],pair_iff.mpr e⟩

theorem raw_iff (m : Matrix true p) (σ : ℕ → U) (τ : ℕ → Z)
    (h : ∀ i, p.free false i → dec (σ i) = τ i) : Real σ p ↔ raw τ p := by
  induction m generalizing σ τ with
  | eq i j => rw [Real,Formula.Real,raw,← h i ⟨rfl,.inl rfl⟩,← h j ⟨rfl,.inr rfl⟩,inj.eq_iff]
  | mem i j => rw [Real,bel,Formula.Real,raw,← h i ⟨rfl,.inl rfl⟩,← h j ⟨rfl,.inr rfl⟩]; rfl
  | neg _ ih => exact not_congr (ih _ _ h)
  | both _ _ j k => exact and_congr (j _ _ (fun _ e => h _ (.inl e))) (k _ _ (fun _ e => h _ (.inr e)))
  | exists' _ e => cases e
  | @bd q i j ne _ ih =>
    have e := h j ⟨fun _ => ne.symm,.inl ⟨rfl,.inr rfl⟩⟩
    have r (x : U) := ih (update σ i x) (update τ i (dec x)) (by
      intro k t; by_cases b : k = i
      · subst k; simp
      rw [update_of_ne b,update_of_ne b]; exact h _ ⟨fun _ => b,.inr t⟩)
    simp only [Real,bounded,Formula.Real,bel,V,raw,update_self,update_of_ne ne.symm,← e]
    constructor
    · rintro ⟨x,a,t⟩; exact ⟨_,a,(r x).mp t⟩
    rintro ⟨x,a,t⟩; obtain ⟨z,rfl⟩ := down a; exact ⟨z,a,(r z).mpr t⟩

theorem separate (m : Matrix true p) (f : ¬p.free false 2) (σ : ℕ → U) : Real σ (.ex 2 (Source.sep p)) := by
  obtain ⟨c,e⟩ := env (dec ∘ σ) (fun i => (decode _).known) p.bound
  obtain ⟨x,h⟩ := (decode (σ 1)).known
  let z := code (all_fine (.cut p x c))
  have t (y : U) : Mem V y z ↔ Mem V y (σ 1) ∧ Real (update σ 0 y) p := by
    change dec y ∈ dec z ↔ dec y ∈ dec (σ 1) ∧ _
    rw [show dec z = _ from dec_code (all_fine (.cut p x c)),← h]
    change dec y ∈ ZFSet.sep (fun z => raw (update (read c).2 0 z) p) (val x) ↔ _
    rw [ZFSet.mem_sep]
    refine and_congr Iff.rfl (raw_iff m (update σ 0 y) (update (read c).2 0 (dec y)) ?_).symm
    intro i a; by_cases b : i = 0
    · subst i; simp
    rw [update_of_ne b,update_of_ne b]; exact (e _ (Formula.free_lt a)).symm
  refine ⟨z,?_⟩
  simp (disch := decide) only [Source.sep,Formula.Real,every_real,Formula.real_imp,
    bel,update_self,update_of_ne,update_comm (show (2 : ℕ) ≠ 0 by decide),Formula.real_update f]
  exact ⟨fun y => (t y).mp,fun y b u => (t y).mpr ⟨b,u⟩⟩

theorem union_set (x : U) : ∃ z, ∀ y, Mem V y z ↔ ∃ t, Mem V t x ∧ Mem V y t := by
  obtain ⟨c,e⟩ := (decode x).known
  refine ⟨code (all_fine (.join c)),fun y => ?_⟩
  rw [Mem,V,dec_code,show val (.join c) = ZFSet.sUnion (dec x) by rw [← e]; rfl,ZFSet.mem_sUnion]
  refine ⟨?_,fun ⟨t,m,j⟩ => ⟨dec t,m,j⟩⟩
  rintro ⟨t,m,j⟩; obtain ⟨k,rfl⟩ := down m; exact ⟨_,m,j⟩

end R5KFairOrdinal
