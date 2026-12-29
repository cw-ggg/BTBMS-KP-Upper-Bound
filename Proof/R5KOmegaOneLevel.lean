import R5KOmegaOneModel

/-! 利用 KPLevels.ClassAbsolute 的语法窗方法核对同一构造层。 -/
set_option autoImplicit false
noncomputable section
namespace R5KOmegaOneRule
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Formula Function Parse
variable {U : Type} {V : Relation U} {A w z f n : U}
namespace Frame
variable (H : Frame V w A) [Nonempty U]

def ambient : Core V := ⟨H.kp,w,H.least⟩
def floorCore : Core (innerH V A) := ⟨H.class_kp,H.natObj,H.same_numbers⟩
def class_passage : Passage (innerH V A) V where
  e := ⟨Subtype.val,Subtype.val_injective⟩
  mem _ _ := Iff.rfl
  down := fun x y m => ⟨⟨y,x.property.down m⟩,rfl⟩
  finite n := by
    constructor
    · intro k b b0
      exact H.least.2 _ b0 _ (k _ H.same_numbers.1)
    exact fun k b b0 => k _ ((class_inductive b).mp b0)

include H

omit H [Nonempty U] in
theorem safe_up {c : D V A} (h : SafeHull (innerH V A) c) : SafeHull V c.val := by
  refine ⟨(transitive c).mp h.1,?_,?_⟩
  · intro x m
    let X : D V A := ⟨x,c.property.down m⟩
    obtain ⟨u,t,v⟩ := h.2.1 X m
    refine ⟨u.val,t,?_,?_⟩
    · intro y n z k
      let Y : D V A := ⟨y,X.property.down n⟩
      exact v.1 Y n ⟨z,Y.property.down k⟩ k
    intro z k
    obtain ⟨y,r,s⟩ := v.2 ⟨z,u.property.down k⟩ k
    exact ⟨y.val,r,s⟩
  intro x m y n
  let X : D V A := ⟨x,c.property.down m⟩
  let Y : D V A := ⟨y,c.property.down n⟩
  obtain ⟨u,t,v⟩ := h.2.2 X m Y n
  refine ⟨u.val,t,fun z => ?_⟩
  constructor
  · intro k
    exact ((v ⟨z,u.property.down k⟩).mp k).imp
      (congrArg Subtype.val) (congrArg Subtype.val)
  rintro (rfl|rfl)
  · exact (v X).mpr (.inl rfl)
  exact (v Y).mpr (.inr rfl)

theorem read_class (p : Well V f n) :
    ∃x y : D V A, x.val=f ∧ y.val=n ∧ Well (innerH V A) x y := by
  letI : Nonempty (D V A) := ⟨H.natObj⟩
  obtain ⟨c,s,w,_,_,_⟩ := H.floorCore.ready H.natObj H.natObj H.natObj
  have h := safe_up s
  have wc : Mem V H.ambient.omega c.val := w
  let B : Passage (inner V c.val) (innerH V A) := {
    e := ⟨fun x => ⟨x.val,c.property.down x.property⟩,
      fun _ _ k => Subtype.ext (congrArg (fun t : D V A => t.val) k)⟩
    mem _ _ := Iff.rfl
    down := fun x y e => ⟨⟨y.val,h.1 _ x.property _ e⟩,Subtype.ext rfl⟩
    finite := fun u => ((H.ambient.passage h.1 wc).finite _).trans
      (H.class_passage.finite ⟨u.val,c.property.down u.property⟩).symm }
  obtain ⟨x,y,j,k,m⟩ := H.ambient.syntax_closed h.1 wc h p
  exact ⟨_,_,j,k,B.well_up m⟩

def class_window : Window (innerH V A) V where
  toPassage := H.class_passage
  read := H.read_class
  nums := fun m => ⟨⟨_,H.natObj.property.down (m _ H.least.1)⟩,rfl⟩

theorem class_history (i g a : D V A) :
    Levels.History.Runs (innerH V A) i g a ↔ Levels.History.Runs V i.val g.val a.val :=
  H.class_window.kp_history_absolute H.ambient _ _ _

theorem class_level (i a : D V A) : RealLevel (innerH V A) i a ↔ RealLevel V i.val a.val := by
  constructor
  · rintro ⟨g,k⟩
    exact ⟨_,(H.class_history _ _ _).mp k⟩
  rintro ⟨g,k⟩
  letI : Nonempty (D V A) := ⟨H.natObj⟩
  obtain ⟨x,t,r⟩ := H.floorCore.layers i ((same_ord i).mpr k.1)
  have e : x.val=a.val := (Levels.History.kp_unique H.ambient ((H.class_history i t x).mp r) k).2
  exact ⟨t,(Subtype.ext e : x=a) ▸ r⟩

theorem contains_level (r : RealLevel V A z) : Hered V A z := by
  obtain ⟨_,p⟩ := H.kp.level_size H.least H.first r
  exact H.sub (r.cumulative H.kp).1 p (fun _ u => u)

theorem firstL (Z : D V A) (r : RealLevel V A Z.val) :
    FirstL (innerH V A) H.topObj H.natObj := by
  letI : Nonempty (D V A) := ⟨H.natObj⟩
  have k := (H.class_kp.w1_iff H.same_numbers _).mpr H.class_first
  refine ⟨k.1,?_,?_⟩
  · rintro (p|⟨f,_,u⟩)
    · exact k.2.1 (.inl p)
    exact k.2.1 (.inr ⟨f,u⟩)
  intro i t
  by_cases h : Zero (innerH V A) i
  · exact .inl h
  obtain ⟨x,m⟩ := not_forall.mp h
  have room : HeadRoom V w Z.val := by
    have v := H.kp.head H.construct H.least H.first r
    exact ⟨H.kp,H.construct,H.least,v,((v.ord H.kp H.least H.first _).mp
      (H.first.omega H.kp H.least)).1⟩
  have i0 := ((room.view.ord H.kp H.least H.first i.val).mp t).1
  obtain ⟨f,l,e⟩ := room.enumerate i0 (x := x.val) (not_not.mp m)
  let F : D V A := ⟨f,Z.property.down l⟩
  exact .inr ⟨F,(H.class_level H.topObj Z).mpr r |>.inside l,(onto_abs _ _ _).mpr e⟩

end Frame

def named := insert Schema.lMarker theory

theorem named_first {p : Formula} (e : p ∈ named) : p.firstOrder :=
  Or.elim e (fun t => t.symm ▸ Schema.lMarker_first) (fun h => (isPure h).first)

theorem forget [Nonempty U] (h : Schema.Models V named) : Schema.Models V Schema.KNamed := by
  rintro p (rfl|e)
  · exact h _ (.inl rfl)
  exact models (fun _ j => h _ (.inr j)) _ e

namespace Frame
variable [Nonempty U] (H : Frame V w A) (Z : D V A)

abbrev smallWorld := nameHead (innerH V A) H.natObj H.topObj Z
abbrev world := nameHead V H.ambient.omega H.topObj.val Z.val

theorem expanded (r : RealLevel V A Z.val) : Schema.Models (H.smallWorld Z) named := by
  letI : Nonempty (D V A) := ⟨H.natObj⟩
  rintro p (rfl|e)
  · obtain ⟨g,h⟩ := (H.class_level H.topObj Z).mpr r
    exact fun _ _ _ => Schema.lMarker_real.mpr ⟨H.topObj,g,Z,H.natObj,
      Schema.Tagged.self _ _ _ _,H.same_numbers,H.firstL Z r,h⟩
  exact of_frame (H.class_kp.retag H.natObj H.topObj Z) H.same_numbers H.class_first
    H.class_cover _ e

end Frame
end R5KOmegaOneRule
