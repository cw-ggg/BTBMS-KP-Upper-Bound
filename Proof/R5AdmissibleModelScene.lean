import R5AdmissibleModelProgram

/-! 三类结构与真实集合之间的接口。数域以及每个程序的运算与 V 相同，
实数域取 N 的全部实数，第三类域取 M 的所有实数族。 -/
namespace R5AdmissibleModel
open GapStudy.Separation GapStudy.ThreeSort.Arithmetic
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA.Second Function BoundedDef Parse
open OrdinalBridge
noncomputable section
variable {U J : Type} {V : ℕ → U → U → Prop} {T : ℕ → J → J → Prop}

theorem rank_lift (P : Passage V T) {d r b g : U} (h : Rank V d r b g) :
    Rank T (P.e d) (P.e r) (P.e b) (P.e g) := by
  have loc {x i} (e : Graph.Entry T (P.e g) x i) :
      ∃ X I, P.e X = x ∧ P.e I = i ∧ Graph.Entry V g X I := by
    obtain ⟨p,m,q⟩ := e
    obtain ⟨p,rfl⟩ := P.down _ _ m
    obtain ⟨⟨X,rfl⟩,I,rfl⟩ := P.coords q
    exact ⟨X,I,rfl,rfl,(P.entry _ _ _).mpr ⟨_,m,q⟩⟩
  refine ⟨(P.ordinal _).mp h.1,(RealLayer.surj_iff P _ _ _).mp h.2.1,?_⟩
  intro x y i j e f
  obtain ⟨X,I,rfl,rfl,u⟩ := loc e
  obtain ⟨Y,J,rfl,rfl,v⟩ := loc f
  obtain ⟨s,t⟩ := h.2.2 _ _ _ _ u v
  exact ⟨P.e.injective.eq_iff.trans (s.trans P.e.injective.eq_iff.symm),
    (P.entry _ _ _).symm.trans (t.trans (P.mem _ _))⟩

namespace Layer
variable [Nonempty U] (L : Layer V)

abbrev M := Inside (inL V) L.c
abbrev named (Z : L.M) := nameHead (inner (inL V) L.c) L.numObj L.height Z

theorem rank_three {Z : L.M} {d r b g : L.M} (h : Rank (L.named Z) d r b g) :
    Rank (inL V) d.val r.val b.val g.val ∧ Rank V d.val.val r.val.val b.val.val g.val.val := by
  have n : Rank (inL V) d.val r.val b.val g.val :=
    rank_lift (L.H.innerCore.passage L.trans L.numObj.property) (d:=d) (r:=r) (b:=b) (g:=g) h
  exact ⟨n,L.H.rank_up n⟩

variable {Z : L.M}

def nums (Z : L.M) : Reduct.Num (L.named Z) ≃ Reduct.Num L.source where
  toFun x := ⟨x.val.val,x.property⟩
  invFun x := ⟨⟨x.val,L.trans _ L.numObj.property _ x.property⟩,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem old_eq (h : Schema.Models (L.named Z) Schema.RankedL) : Z.val = L.z := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  obtain ⟨g,p⟩ := RealLayer.named_level (Ω:=L.numObj) (A:=L.height) (Z:=Z) h
  have v : RealLevel (inL V) L.a Z.val :=
    ⟨_,(L.H.innerCore.history L.numObj.property (RealLayer.safe L.trans L.model) L.height g Z).mp p⟩
  obtain ⟨_,_,e⟩ := L.H.class_kp.layers L.least.1
  exact (e _ v).trans (e _ L.level).symm

theorem programs (h : Schema.Models (L.named Z) Schema.RankedL) (B : Scene (L.named Z)) :
    SameLanguage B.model.pred (Eliminate.relation L.lifted) ((L.nums Z).trans L.numbers) := by
  have eq := L.old_eq h
  let o : Old (L.named Z) ≃ Old L.source := {
    toFun x := ⟨x.val.val,show Mem (inL V) x.val.val L.z from eq ▸
      (show Mem (inL V) x.val.val Z.val from x.property)⟩
    invFun x := by
      have e : Mem (inL V) x.val Z.val := eq.symm ▸ (show Mem (inL V) x.val L.z from x.property)
      exact ⟨⟨x.val,L.trans _ Z.property _ e⟩,e⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  have same : SameLanguage (part (L.named Z)) (part L.source) o := by
    constructor
    intro k x y
    match k with
    | 3 => exact Subtype.val_inj.symm.trans (by change x.val.val = Z.val ↔ x.val.val = L.z; rw [eq])
    | 5 | 7 => exact Subtype.val_inj.symm
    | 9 => change Mem (inL V) x.val.val Z.val ↔ Mem (inL V) x.val.val L.z; rw [eq]
    | 0 | 1 | 2 | 4 | 6 | 8 | _+10 => rfl
  have num : B.H.omega = L.numObj := (B.H.nameOmega _).mpr rfl
  have w : o (NatPlus.wObj B.H) = NatPlus.wObj L.original := by
    apply Subtype.ext
    exact (congrArg (fun x : L.M => x.val) num).trans L.original_omega.symm
  constructor
  intro k x y
  have s := same.run (BareRun.formula k) (NatPlus.wObj B.H)
    (OldInduction.old B.H x) (OldInduction.old B.H y)
  rw [w] at s
  exact s.trans (L.numbers_iso.rel k (L.nums Z x) (L.nums Z y))

/-- 对任意实数子域良序，同一张集合图在三层都是序同构。 -/
def Clocks (B : Scene (L.named Z)) : Prop :=
  letI : Nonempty L.M := ⟨L.numObj⟩
  ∀ I E : B.model.F, GapStudy.RealClock.Clock B.ground I E →
    ∃ r b g : L.M, B.Displays E r ∧ Linear (L.named Z) I.val r ∧
      Rank (L.named Z) I.val r b g ∧
      Rank (inL V) I.val.val r.val b.val g.val ∧
      Rank V I.val.val.val r.val.val b.val.val g.val.val

theorem clocks (B : Scene (L.named Z)) : L.Clocks B := by
  letI : Nonempty L.M := ⟨L.numObj⟩
  intro I E h
  obtain ⟨r,b,g,p,q,k⟩ := B.ranked_clock I E h
  exact ⟨r,b,g,p,q,k,L.rank_three (Z:=Z) k⟩

def ActualScene : Prop :=
  letI : Nonempty L.M := ⟨L.numObj⟩
  ∃ Z : L.M, Z.val = L.z ∧ Schema.Models (L.named Z) Schema.RankedL ∧
    ∃ B : Scene (L.named Z), SameLanguage B.model.pred (Eliminate.relation L.lifted)
      ((L.nums Z).trans L.numbers) ∧ AllReals (inL V) L.H.natural B.D.val ∧
      (∃ F, ∀ b, Mem (inL V) b F ↔ ∃ X : B.model.F, X.val.val = b) ∧
      L.Clocks B ∧ GapStudy.RealClock.Scheme B.ground ∧
      ∃ I E : B.model.F, (∀ x, B.model.upper x I) ∧ GapStudy.RealClock.Clock B.ground I E

theorem actual_scene : L.ActualScene := by
  letI : Nonempty L.M := ⟨L.numObj⟩
  obtain ⟨Z,h,B,_,_,_,real,scheme,full,_⟩ := L.realizes
  refine ⟨Z,L.old_eq h,h,B,L.programs h B,real,?_,L.clocks B,scheme,full⟩
  obtain ⟨F,p⟩ := L.families B.D
  refine ⟨F,fun b => (p b).trans ?_⟩
  constructor
  · rintro ⟨x,rfl,u⟩
    exact ⟨⟨x,u⟩,rfl⟩
  rintro ⟨X,rfl⟩
  exact ⟨X.val,rfl,X.property⟩
end Layer

/-- 从环境中对内部码的检验到固定命名程序的排名。 -/
theorem from_D₁ [Nonempty U] (h : D₁ V) :
    ∃ L : Layer V, L.ActualScene ∧
      CheckedKP (inL V) L.c ∧
      (∀ f, Val.FunctionTo (inL V) L.c f → Mem (inL V) f L.c) ∧
      (∀ Q, InternalWO L.original Q → L.RankedRaw Q ∧ InternalWO L.lifted Q) ∧
      (∀ b, Sub (inL V) b L.H.natural → Mem (inL V) b L.c) ∧
      FirstUncountable (inner (inL V) L.c) L.height L.numObj ∧
      (∀ Q, derives GapStudy.RealClock.R Q → L.RankedProgram Q ∧
        Valid L.target (fun _ => True) (Original.wo Q)) ∧
      ∀ Q, Valid L.source (fun _ => True) (Original.wo Q) → L.RankedProgram Q ∧
        Valid L.target (fun _ => True) (Original.wo Q) := by
  obtain ⟨L⟩ := layer h
  exact ⟨L,L.actual_scene,L.checked_in_L,fun _ h => L.finite_parameters h,
    fun Q k => ⟨L.rank_raw Q k,L.raw_up (L.rank_raw Q k)⟩,
    L.shared,L.same_first,L.rank_realClock,L.rank_from_L⟩

end
end R5AdmissibleModel
