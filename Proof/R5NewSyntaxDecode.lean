import R5NewSyntaxFrame
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5600
namespace R5NewSyntax
open GapStudy.ThreeSort GapStudy.Refutation R5NewStation
namespace FO
set_option linter.unusedSimpArgs false
variable {M : Model} {D : Table} (C : Chart M D)

namespace Frame
variable {d : M.U} (h : Frame d)

abbrev site (h : Frame d) : Site where
  W := {w : M.U // M.test .isW w d d d d}
  Hom w v := {f : M.U // M.test .isH w.val v.val f d d}
  unit w := ⟨M.op .unit w.val d d d d,h.unit _ w.property⟩
  comp {w v u} f g := ⟨M.op .comp w.val v.val u.val f.val g.val,
    h.comp _ _ _ _ _ w.property v.property u.property f.property g.property⟩

abbrev fiberR : Fibre h.site where
  D w := {z : M.U // M.test .isR w.val z d d d}
  map {w v} f z := ⟨M.op .mapR w.val v.val f.val z.val d,
    h.mapR _ _ _ _ w.property v.property f.property z.property⟩
  one {w} z := Subtype.ext (h.oneR _ _ w.property z.property)
  two {w v u} f g z := Subtype.ext (h.twoR _ _ _ _ _ _ w.property v.property u.property
    f.property g.property z.property)

abbrev fiberF : Fibre h.site where
  D w := {z : M.U // M.test .isF w.val z d d d}
  map {w v} f z := ⟨M.op .mapF w.val v.val f.val z.val d,
    h.mapF _ _ _ _ w.property v.property f.property z.property⟩
  one {w} z := Subtype.ext (h.oneF _ _ w.property z.property)
  two {w v u} f g z := Subtype.ext (h.twoF _ _ _ _ _ _ w.property v.property u.property
    f.property g.property z.property)

abbrev fiberA : Fibre h.site where
  D w := {z : M.U // M.test .isA w.val z d d d}
  map {w v} f z := ⟨M.op .mapA w.val v.val f.val z.val d,
    h.mapA _ _ _ _ w.property v.property f.property z.property⟩
  one {w} z := Subtype.ext (h.oneA _ _ w.property z.property)
  two {w v u} f g z := Subtype.ext (h.twoA _ _ _ _ _ _ w.property v.property u.property
    f.property g.property z.property)

abbrev fiberT : Fibre h.site where
  D w := {z : M.U // M.test .isT w.val z d d d}
  map {w v} f z := ⟨M.op .mapT w.val v.val f.val z.val d,
    h.mapT _ _ _ _ w.property v.property f.property z.property⟩
  one {w} z := Subtype.ext (h.oneT _ _ w.property z.property)
  two {w v u} f g z := Subtype.ext (h.twoT _ _ _ _ _ _ w.property v.property u.property
    f.property g.property z.property)

abbrev table : Table where
  S := h.site
  N := {n : M.U // M.test .isN n d d d d}
  zero := ⟨M.op .zero d d d d d,h.zero⟩
  succ n := ⟨M.op .succ n.val d d d d,h.succ _ n.property⟩
  R := h.fiberR
  F := h.fiberF
  A := h.fiberA
  T := h.fiberT
  read {w} a := {
    n i := ⟨M.op (.readN i) w.val a.val d d d,h.readN i _ _ w.property a.property⟩
    r i := ⟨M.op (.readR i) w.val a.val d d d,h.readR i _ _ w.property a.property⟩
    c i := ⟨M.op (.readF i) w.val a.val d d d,h.readF i _ _ w.property a.property⟩
  }
  number {w} a n := ⟨M.op (.number) w.val a.val n.val d d,h.number _ _ _ w.property a.property n.property⟩
  real {w} a x := ⟨M.op (.real) w.val a.val x.val d d,h.real _ _ _ w.property a.property x.property⟩
  fam {w} a y := ⟨M.op (.fam) w.val a.val y.val d d,h.fam _ _ _ w.property a.property y.property⟩
  E w := ⟨M.op (.flag) w.val d d d d,h.flag _ w.property⟩
  rel i n j := M.test (.rel i) n.val j.val d d d
  χ  n j := M.test (.chi) n.val j.val d d d
  P i w := M.test (.pay i) w.val d d d d
  m  {w} n x := M.test (.mem) w.val n.val x.val d d
  u  {w} x y := M.test (.elem) w.val x.val y.val d d
  O i {w} t a := M.test (.mark i) w.val t.val a.val d d
  V p {w} t a := M.test (.vote p) w.val t.val a.val d d
  AN l {w} x a := M.test (.authN l) w.val x.val a.val d d
  AR k l {w} y a := M.test (.authR k l) w.val y.val a.val d d

theorem guarded {X : Type} (p : X → Prop) (z : X) : p z ↔ ∃ y : Subtype p, y.val = z :=
  ⟨fun a => ⟨⟨z,a⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.property⟩

abbrev chart : Chart M h.table where
  d := d
  W z := z.val
  injW := Subtype.val_injective
  N z := z.val
  injN := Subtype.val_injective
  H {_ _} z := z.val
  injH {_ _} := Subtype.val_injective
  R {_} z := z.val
  injR {_} := Subtype.val_injective
  F {_} z := z.val
  injF {_} := Subtype.val_injective
  A {_} z := z.val
  injA {_} := Subtype.val_injective
  T {_} z := z.val
  injT {_} := Subtype.val_injective
  zero  := rfl
  succ n := rfl
  unit w := rfl
  comp w v u f g := rfl
  mapR w v f x := rfl
  mapF w v f y := rfl
  mapA w v f a := rfl
  mapT w v f t := rfl
  readN i w a := rfl
  readR i w a := rfl
  readF i w a := rfl
  number w a n := rfl
  real w a x := rfl
  fam w a y := rfl
  flag w := rfl
  isW z := ⟨fun e => ⟨⟨z,e⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.property⟩
  isN z := ⟨fun e => ⟨⟨z,e⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.property⟩
  isH w v z := ⟨fun e => ⟨⟨z,e⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.property⟩
  isR w z := ⟨fun e => ⟨⟨z,e⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.property⟩
  isF w z := ⟨fun e => ⟨⟨z,e⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.property⟩
  isA w z := ⟨fun e => ⟨⟨z,e⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.property⟩
  isT w z := ⟨fun e => ⟨⟨z,e⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.property⟩
  rel i n j := Iff.rfl
  chi n j := Iff.rfl
  pay i w := Iff.rfl
  mem w n x := Iff.rfl
  elem w x y := Iff.rfl
  mark i w t a := Iff.rfl
  vote p w t a := Iff.rfl
  authN l w x a := Iff.rfl
  authR k l w y a := Iff.rfl
end Frame
end FO
end R5NewSyntax
