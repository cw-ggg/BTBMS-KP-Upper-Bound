import R5KUniformSourceModel

/-! 解释自然数、ω₁ 与全部实数。只在这个特定的外部模型使用全集分离。 -/
set_option autoImplicit false
noncomputable section
namespace R5KUniformSource.Model
open Ordinal R4Logic GapStudy.Separation
open OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin OneY.PairPTO.ACA.Second

def ord {α : Ordinal.{0}} (h : α ≤ Ω) := (ordExists α h).choose
@[simp] theorem el_ord {α : Ordinal.{0}} (h : α ≤ Ω) : el (ord h) = α.toZFSet :=
  (ordExists α h).choose_spec
abbrev top := ord (le_refl Ω)
abbrev nat := ord omega0_lt_omega_one.le
abbrev digit (i : ℕ) := ord ((natCast_lt_omega0 i).trans omega0_lt_omega_one).le

theorem transitive {x : U} {α : Ordinal.{0}} (e : el x = α.toZFSet) : Head.Trans V x := by
  intro y m z b
  change el y ∈ el x at m
  change el z ∈ el x
  rw [e] at m ⊢
  obtain ⟨β,l,k⟩ := mem_toZFSet_iff.mp m
  change el z ∈ el y at b
  rw [← k] at b
  obtain ⟨γ,u,f⟩ := mem_toZFSet_iff.mp b
  exact mem_toZFSet_iff.mpr ⟨_,u.trans l,f⟩

theorem nat_iff (x : U) : Mem V x nat ↔ ∃ i, digit i = x := by
  rw [Mem,V,nat,el_ord,mem_toZFSet_iff]
  constructor
  · rintro ⟨α,l,e⟩; obtain ⟨i,rfl⟩ := lt_omega0.mp l
    exact ⟨i,inj ((el_ord ..).trans e)⟩
  rintro ⟨i,rfl⟩; exact ⟨_,natCast_lt_omega0 i,(el_ord _).symm⟩

theorem digit_iff (x : U) (i : ℕ) : Mem V x (digit i) ↔ ∃ j < i, digit j = x := by
  rw [Mem,V,digit,el_ord,mem_toZFSet_iff]
  constructor
  · rintro ⟨α,l,e⟩; obtain ⟨j,rfl⟩ := lt_omega0.mp (l.trans (natCast_lt_omega0 i))
    exact ⟨j,Nat.cast_lt.mp l,inj ((el_ord ..).trans e)⟩
  rintro ⟨j,l,rfl⟩; exact ⟨_,Nat.cast_lt.mpr l,(el_ord _).symm⟩

theorem numbers : NumberSet V nat := by
  have z : Index.Zero V (digit 0) := by intro x k; obtain ⟨_,l,_⟩ := (digit_iff ..).mp k; omega
  have s (i : ℕ) : Check.Succ V (digit i) (digit (i+1)) := by
    intro x; rw [digit_iff,digit_iff,Nat.exists_lt_succ_right,eq_comm (a:=x)]
  have m (i) : Mem V (digit i) nat := (nat_iff _).mpr ⟨_,rfl⟩
  refine ⟨⟨_,m 0,z⟩,?_,?_⟩
  · intro x t; obtain ⟨i,rfl⟩ := (nat_iff x).mp t; exact ⟨_,m _,s i⟩
  intro x t; obtain ⟨i,rfl⟩ := (nat_iff x).mp t
  cases i with
  | zero => exact .inl z
  | succ i => exact .inr ⟨_,m _,s i⟩

theorem noMap (f : U) : ¬Graph.Surj V f nat top := by
  intro h
  choose g hg using fun i => (h.1.2 _ ((nat_iff _).mpr ⟨i,rfl⟩))
  obtain ⟨y,m,k⟩ := R5KNewBase.omitted (fun i => el (g i))
  have e : y ∈ el top := by rw [top,el_ord]; exact m
  obtain ⟨u,rfl⟩ := down e
  obtain ⟨x,l⟩ := (h.2 u).mp e
  obtain ⟨i,rfl⟩ := (nat_iff _).mp (h.1.domain l)
  exact k i (congrArg el (h.1.single (hg _).1 l))

instance : Nonempty U := ⟨nat⟩

theorem modelK : Schema.Models V Schema.K := by
  apply Source.models models numbers (a:=top)
  · refine ⟨transitive (el_ord _),fun x l => ?_⟩
    rw [Mem,V,top,el_ord,mem_toZFSet_iff] at l
    obtain ⟨_,_,e⟩ := l
    exact transitive e.symm
  · intro z; apply z nat
    rw [Mem,V,top,nat,el_ord,el_ord]; exact R5KNewBase.small_lt
  exact fun ⟨f,e⟩ => noMap f e

theorem full : ∃ (W : Relation U) (_ : HeadData W),
    Schema.Models W Schema.KNamed ∧ ∀ P, Reals W P := by
  obtain ⟨W,e,k⟩ := Schema.name_K modelK
  obtain ⟨B,l⟩ := Schema.head_of_named k
  have H : HeadData W := l.symm ▸ B.lifted
  refine ⟨W,H,k,fun P => ?_⟩
  let p (x : U) := ∃ h : NatObj W x, P ⟨x,h⟩
  obtain ⟨z,t⟩ := separate H.omega p
  rw [e] at t
  refine ⟨z,fun x m => (H.numbers _).mpr ((t x).mp m).1,?_⟩
  funext x
  apply propext
  change Mem W x.val z ↔ P x
  rw [t]
  exact ⟨fun h => h.2.elim fun _ v => v,fun v => ⟨(H.numbers _).mp x.property,x.property,v⟩⟩
end R5KUniformSource.Model
