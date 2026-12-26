import R5AdmissibleModelScene
import R5AdmissibleSemantics
import R5AdmissibleDomainTheory

/-! N 中的一个载体、一张表和一个已选定的全域良序。 -/
set_option autoImplicit false
namespace R5UpperTruth
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef Parse Truth
open R5AdmissibleModel R5AdmissibleSemantics OrdinalBridge GapStudy.RealClock
noncomputable section
variable {U : Type} [Nonempty U] {V : ℕ → U → U → Prop} (L : Layer V)

def window (Z : L.M) : Window (L.named Z) (inL V) :=
  let w := L.H.innerCore.asWindow (RealLayer.safe L.trans L.model) L.numObj.property
  ⟨⟨w.e,w.mem,w.down,w.finite⟩,w.read,w.nums⟩

structure Frame where
  Z : L.M
  hc : Z.val = L.z
  marked : Schema.Models (L.named Z) Schema.RankedL
  B : Scene (L.named Z)
  shared : AllReals (inL V) L.H.natural B.D.val
  standardScheme : letI : Nonempty L.M := ⟨L.numObj⟩; Scheme B.ground
  W : B.model.F
  full : letI : Nonempty L.M := ⟨L.numObj⟩; Clock B.ground (allR B) W
  fam : Obj V
  c : Obj V
  d : Obj V
  t : Obj V
  families : ∀x, Mem (inL V) x fam ↔ Mem (inL V) x L.c ∧ Sub (inL V) x B.D.val
  ad : Adjoins (inL V) L.c fam c
  row : RowTest (inL V) c d t

theorem frame : Nonempty (Frame L) := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  letI : Nonempty L.M := ⟨L.numObj⟩
  obtain ⟨Z,hc,h,B,_,real,_,_,sch,_⟩ := L.actual_scene
  have vl := RealLayer.level_vl L.H.class_kp L.H.same_numbers L.numObj.property L.topLevel L.model
  obtain ⟨W,w⟩ := designated B (tag_constructible vl L.numObj L.height Z)
  obtain ⟨F,c,d,t,k,ad,row⟩ := outer_domain L.H.innerCore L.c B.D.val
  exact ⟨⟨Z,hc,h,B,real,sch,W,w,F,c,d,t,k,ad,row⟩⟩

namespace Frame
variable {L} (A : Frame L)

theorem numbers : A.B.H.omega = L.numObj := (A.B.H.nameOmega _).mpr rfl

theorem inside (x : L.M) : Mem (inL V) x.val A.c := (A.ad _).mpr (.inl x.property)

theorem trans : Head.Trans (inL V) A.c := by
  intro x h y k
  apply (A.ad _).mpr
  rcases (A.ad _).mp h with m|rfl
  · exact .inl (L.trans _ m _ k)
  exact .inl (((A.families _).mp k).1)

theorem fam_iff (x : Obj V) : Mem (inL V) x A.fam ↔ ∃Y : A.B.model.F, Y.val.val=x := by
  rw [A.families]
  constructor
  · rintro ⟨m,s⟩
    exact ⟨⟨⟨x,m⟩,fun y => s y.val⟩,rfl⟩
  rintro ⟨Y,rfl⟩
  exact ⟨Y.val.property,fun y m => Y.property ⟨y,L.trans _ Y.val.property _ m⟩ m⟩

theorem real_iff (x : Obj V) : Mem (inL V) x A.B.D.val ↔ ∃Y : A.B.model.R, Y.val.val=x := by
  constructor
  · intro m
    exact ⟨⟨⟨x,L.trans _ A.B.D.property _ m⟩,m⟩,rfl⟩
  rintro ⟨Y,rfl⟩
  exact Y.property

theorem num_iff (x : Obj V) : Mem (inL V) x L.H.natural ↔ ∃Y : A.B.model.N, Y.val.val=x := by
  constructor
  · intro m
    exact ⟨⟨⟨x,L.trans _ L.numObj.property _ m⟩,m⟩,rfl⟩
  rintro ⟨Y,rfl⟩
  exact Y.property

local instance hasM : Nonempty L.M := ⟨L.numObj⟩

/-- 指定关系的图在 M 中，N 与环境中同一图都有序数排名。 -/
theorem ranked : ∃ r b g : L.M,
    A.B.Displays A.W r ∧ Rank (L.named A.Z) A.B.D r b g ∧
    Rank (inL V) A.B.D.val r.val b.val g.val ∧
    Rank V A.B.D.val.val r.val.val b.val.val g.val.val ∧
    HasLeast (inL V) A.B.D.val r.val := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  obtain ⟨r,b,g,e,_,m,n,v⟩ := L.clocks A.B (allR A.B) A.W A.full
  exact ⟨r,b,g,e,m,n,v,n.least L.H.class_kp⟩

theorem validates : ∀p ∈ R5AdmissibleDomain.S,
    Valid (GapStudy.ThreeSort.Tagged.assign A.B.model) (fun _ => True) p := by
  exact R5AdmissibleDomain.validates A.B.ground A.standardScheme
    ⟨A.W,allR A.B,fun x => x.property,A.full⟩

theorem programs (k : ℕ) : ∃r : L.M,
    ∀x y : A.B.model.N, Graph.Entry (inL V) r.val x.val.val y.val.val ↔
      Eliminate.relation L.lifted k (L.numbers (L.nums A.Z x)) (L.numbers (L.nums A.Z y)) := by
  obtain ⟨r,_,p⟩ := program_graph A.B k
  exact ⟨r,fun x y => ((window L A.Z).entry r x.val y.val).symm.trans
    ((p x y).trans ((L.programs A.marked A.B).rel k x y))⟩

end Frame
end
end R5UpperTruth
