import R5KWideTransferBuffer

/-! 同母表内的映射直接满足原图 Reflected。不对所有原登记闭合。 -/
set_option autoImplicit false
noncomputable section
namespace R5KWideTransfer
open R5KLowerRestart Route FairRun R5KFullRoute OmegaY.PTO.Gap Ordinal
variable {Q : Declared.Order} {S : Finset (Row Q)} {n : ℕ}

theorem Table.inject (t : Table S n) : Function.Injective (fun x : S => t.slot x.val) := by
  letI := Q.wo
  intro x y h
  rcases trichotomous (r:=Prior Q) x.val y.val with l|e|l
  · exact ((t.inner _ x.property _ y.property l).lt.ne h).elim
  · exact Subtype.ext e
  exact ((t.inner _ y.property _ x.property l).lt.ne h.symm).elim

theorem Table.compare (t : Table S n) {x y : Row Q} (a : x ∈ S) (d : y ∈ S) :
    t.slot x < t.slot y ↔ Prior Q x y := by
  letI := Q.wo
  refine ⟨fun l => ?_,fun l => (t.inner _ a _ d l).lt⟩
  rcases trichotomous (r:=Prior Q) x y with u|rfl|u
  · exact u
  · exact (lt_irrefl _ l).elim
  exact (l.asymm (t.inner _ d _ a u).lt).elim

namespace Buffer
variable (b : Buffer S (n+1)) (c : Row Q) (hc : c ∈ S)

def copy : X → X := Function.extend (fun x : S => b.read.slot x.val)
  (fun x => (b.turn c hc).read.slot x.val) id

theorem image {x : Row Q} (h : x ∈ S) : b.copy c hc (b.read.slot x) = (b.turn c hc).read.slot x :=
  b.read.inject.extend_apply _ _ ⟨x,h⟩

theorem reflect : route.Reflected (b.read.slot c) b.read.tip (S.toList.map b.read.slot)
    (b.read.internal n) (b.read.ends n) (b.copy c hc) := by
  let v := (b.turn c hc).read
  have pts (a : X) (h : a ∈ S.toList.map b.read.slot) : ∃ x ∈ S, b.read.slot x = a := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact ⟨_,Finset.mem_toList.mp hx,rfl⟩
  constructor
  · intro x ex y ey l
    obtain ⟨x,hx,rfl⟩ := pts _ ex
    obtain ⟨y,hy,rfl⟩ := pts _ ey
    rw [b.image c hc hx,b.image c hc hy]
    exact (v.compare hx hy).mpr ((b.read.compare hx hy).mp l)
  · intro x ex
    obtain ⟨x,hx,rfl⟩ := pts _ ex
    rw [b.image c hc hx]; exact (v.last _ hx).lt
  · intro x ex l
    obtain ⟨x,hx,rfl⟩ := pts _ ex
    rw [b.image c hc hx]; exact b.fixed c hc ((b.read.compare hx hc).mp l)
  · intro x ex
    obtain ⟨x,hx,rfl⟩ := pts _ ex
    rw [b.image c hc hx]; exact b.left c hc hx
  · intro e he
    obtain ⟨x,hx,y,hy,l,rfl⟩ := b.read.mem.mp he
    dsimp only
    rw [b.image c hc hx,b.image c hc hy]
    exact v.inner x hx y hy l
  intro e he
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
  have a := Finset.mem_toList.mp hx
  dsimp only
  rw [b.image c hc a]
  exact v.last _ a
end Buffer

#print axioms Buffer.reflect
end R5KWideTransfer
