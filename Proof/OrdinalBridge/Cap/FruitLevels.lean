import OrdinalBridge.Cap.FruitCost

/-! Close the same guarded interval under all finite sums, powers and decorated packets. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.More
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested
open scoped Ordinal
noncomputable section
variable {δ : Bands}
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z v : X} {I J S T : Finset X}
  {k q j t u a b h n : ℕ} {C : Env X} {V B Y A : Diagram} {ρ : ℕ → ℕ}
variable {α β : Ordinal.{0}} {D : Trail}

def RoomAt (W : Static L ((· < ·) : X → X → Prop)) (α : Ordinal.{0}) :=
  ∀ C, Fits W C W.p → ∃ S, All W C S ∧ Below S W.p ∧ Strong W S α

theorem RoomAt.zero : RoomAt W 0 := fun _ _ => ⟨∅,by simp [All],by simp [Below],.zero⟩

theorem RoomAt.add (s : RoomAt W α) (t : RoomAt W β) : RoomAt W (α+β) := by
  intro C g
  obtain ⟨S,gs,bs,ss⟩ := s C g
  obtain ⟨T,gt,bt,st⟩ := t (C.more S) (Fits.more.mpr ⟨g,bs⟩)
  exact ⟨S ∪ T,Finset.forall_mem_union.mpr ⟨gs,fun _ ht => (Fits.more.mp (gt _ ht)).1⟩,
    Finset.forall_mem_union.mpr ⟨bs,bt⟩,ss.add st (fun _ ht => (Fits.more.mp (gt _ ht)).2)⟩

theorem RoomAt.one (l : L j n) : RoomAt W 1 := by
  intro C g
  obtain ⟨x,gx,xp⟩ := send (W.initial n) l g
  exact ⟨{x},by simpa [All] using gx,by simpa [Below] using W.valid xp,.one⟩

theorem RoomAt.power (s : RoomAt W α) (l : L j n) : RoomAt W (ω ^ α) := by
  intro C g
  obtain ⟨x,gx,xp⟩ := send (W.initial n) l g
  obtain ⟨S,gs,bs,ss⟩ := s (C.guard j x) (Fits.guard.mpr ⟨g,xp⟩)
  exact ⟨insert x S,(Finset.forall_mem_insert ..).mpr ⟨gx,fun _ ht => (Fits.guard.mp (gs _ ht)).1⟩,
    (Finset.forall_mem_insert ..).mpr ⟨W.valid xp,bs⟩,ss.power (k:=j) (fun _ ht => (Fits.guard.mp (gs _ ht)).2)⟩

theorem RoomAt.bound [WellFoundedLT X] (s : RoomAt W α) :
    α ≤ typein ((· < ·) : X → X → Prop) W.p := by
  let C : Env X := ⟨∅,∅,by simp⟩
  obtain ⟨_,g,b,h⟩ := s C (by simp [C,Fits])
  exact h.bound g (fun _ ht => (typein_lt_typein _).mpr (b _ ht))

variable [IsWellOrder ℕ L]

structure Setup (W : Static L ((· < ·) : X → X → Prop)) (k q : ℕ) (ρ : ℕ → ℕ) (δ : Bands) (j n : ℕ) : Prop where
  pay : Pays W k epsilon
  lo : L k q
  scale : ScalePair L q ρ δ
  hi : L δ.high j
  step : L j n
  start : R four ≤ typein L j


theorem levels (W : Static L ((· < ·) : X → X → Prop)) (ha : ω+ω+(R four+1)+1 < type L) :
    ∃ k q ρ δ j n, Setup W k q ρ δ j n := by
  obtain ⟨k,q,ρ,r,j,n,pay,lo,g,hi,jn,h⟩ := Reach.levels W ha
  have q1 : L q (r 1) := by rw [←g.low.base];exact g.below _ _
  exact ⟨k,q,ρ,⟨r 0,r 1⟩,j,n,pay,lo,⟨g.low,fun i => g.below i 0,g.rise (Nat.zero_lt_one),q1⟩,hi 1,jn,h⟩

def blocks (D : Trail) := four ++ body 0 1 4 D

theorem place (o : Setup W k q ρ δ j n) (val : ValidTail D) (ne : D ≠ []) (s : RoomAt W (mass D))
    (p : Path IBLP.D (blocks D)) : RoomAt W (R (blocks D)) := by
  intro C g
  obtain ⟨x,gx,xp⟩ := send (W.initial n) o.step g
  obtain ⟨a,b,ga,gb,ab,bp⟩ := Higher.pair (W.initial n) o.step (C:=C.guard j x)
    (Fits.guard.mpr ⟨g,xp⟩)
  have kj := _root_.trans o.lo (_root_.trans o.scale.top o.hi)
  have xa := W.weaken (Fits.guard.mp ga).2 kj
  have xb := W.weaken (Fits.guard.mp gb).2 kj
  have site : Seat δ W k q ρ x Nested.blank 0 x {a,b} four :=
    .base (by decide) ((height ab o.start).mono (Finset.subset_insert ..)) (by simp [xa,xb])
  have below : Below {a,b} W.p := by simp [Below,W.valid bp,W.valid (W.trans ab bp)]
  obtain ⟨z,gz,zp⟩ := send (W.initial n) o.step (C:=(C.guard j x).more {a,b})
    (Fits.more.mpr ⟨Fits.guard.mpr ⟨g,xp⟩,below⟩)
  have xz := (Fits.guard.mp (Fits.more.mp gz).1).2
  have bz := (Fits.more.mp gz).2
  obtain ⟨J,gj,bj,sj⟩ := (s.add (.one o.step)) (C.guard δ.high z) (Fits.guard.mpr ⟨g,W.weaken zp o.hi⟩)
  have idx : Index W δ.high z J (mass D) := ⟨sj,fun _ ht => (Fits.guard.mp (gj _ ht)).2⟩
  have ih : Prior δ W k q ρ (R (blocks D)) := fun s t b a p _ => tree_cost o.scale o.pay o.lo s t b a p
  have cost := bundle_bound o.scale o.lo ih site (.global _) ⟨val,ne⟩ bz
    (W.weaken xz (_root_.trans o.scale.rise o.hi)) idx p rfl
  refine ⟨_,(Finset.forall_mem_insert ..).mpr ⟨gx,Finset.forall_mem_union.mpr ⟨?_,?_⟩⟩,
    (Finset.forall_mem_insert ..).mpr ⟨W.valid xp,Finset.forall_mem_union.mpr ⟨below,
      (Finset.forall_mem_insert ..).mpr ⟨W.valid zp,bj⟩⟩⟩,cost⟩
  · simp [(Fits.guard.mp ga).1,(Fits.guard.mp gb).1]
  exact (Finset.forall_mem_insert ..).mpr ⟨(Fits.guard.mp (Fits.more.mp gz).1).1,fun _ ht => (Fits.guard.mp (gj _ ht)).1⟩

#print axioms RoomAt.power
#print axioms RoomAt.add
#print axioms levels
#print axioms place
end
end OrdinalBridge.TbmsLower.Higher.Multi.More
