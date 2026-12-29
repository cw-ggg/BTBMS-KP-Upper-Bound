import R5KWideTransferMatrix

/-! 允许控制点和内部点属于不同段。先读有限个原行，再共同反射一次。 -/
set_option autoImplicit false
noncomputable section
namespace R5KWideTransfer
open R5KLowerRestart Route FairRun R5KLowerGap R5KFullRoute OmegaY.PTO.Gap Ordinal

variable {Q : Declared.Order}

def index (S : Finset (Row Q)) (x : Row Q) : ℕ := by
  classical
  exact (S.filter fun y => Prior Q y x).card

theorem index_inc {S : Finset (Row Q)} {x y : Row Q} (hx : x ∈ S) (l : Prior Q x y) :
    index S x < index S y := by
  classical
  letI := Q.wo
  apply Finset.card_lt_card
  constructor
  · intro a ha
    obtain ⟨v,w⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨v,(typein_lt_typein (Prior Q)).mp
      (((typein_lt_typein _).mpr w).trans ((typein_lt_typein _).mpr l))⟩
  intro h
  have d := (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨hx,l⟩))).2
  exact (lt_irrefl _) ((typein_lt_typein (Prior Q)).mpr d)

structure Table (S : Finset (Row Q)) (n : ℕ) where
  slot : Row Q → X
  tip : X
  inner : ∀ x ∈ S, ∀ y ∈ S, Prior Q x y → link n (slot x) (slot y)
  last : ∀ x ∈ S, link n (slot x) tip

def table (S : Finset (Row Q)) (n : ℕ) : Table S n where
  slot x := mother.slot (n + index S x)
  tip := mother.slot (n + S.card)
  inner x hx _ _ l := mother.uniform (Nat.le_add_right ..) (Nat.add_lt_add_left (index_inc hx l) _)
  last x h := by
    classical
    apply mother.uniform (Nat.le_add_right ..)
    apply Nat.add_lt_add_left
    apply Finset.card_lt_card
    letI := Q.wo
    exact Finset.filter_ssubset.mpr ⟨x,h,fun l => (lt_irrefl _) ((typein_lt_typein (Prior Q)).mpr l)⟩

namespace Table
variable {S : Finset (Row Q)} {n : ℕ}

def internal (t : Table S n) (k : ℕ) : List route.Triple := by
  classical
  exact S.toList.flatMap fun y => ((S.filter fun x => Prior Q x y).toList.map fun x =>
    (t.slot x,t.slot y,bill k))

def ends (t : Table S n) (k : ℕ) : List route.Pair := S.toList.map fun x => (t.slot x,bill k)

theorem mem (t : Table S n) {k : ℕ} {e : route.Triple} : e ∈ t.internal k ↔
    ∃ x ∈ S, ∃ y ∈ S, Prior Q x y ∧ e = (t.slot x,t.slot y,bill k) := by
  classical
  unfold internal
  constructor
  · intro h
    obtain ⟨y,hy,g⟩ := List.mem_flatMap.mp h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp g
    obtain ⟨a,b⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hx)
    exact ⟨x,a,y,Finset.mem_toList.mp hy,b,rfl⟩
  rintro ⟨x,hx,y,hy,l,rfl⟩
  exact List.mem_flatMap.mpr ⟨y,Finset.mem_toList.mpr hy,List.mem_map.mpr
    ⟨x,Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hx,l⟩),rfl⟩⟩

/-- 反射输出仍是完整价表，可直接接受下一条控制请求。 -/
theorem reflect (t : Table S (n+1)) (c : Row Q) (hc : c ∈ S) :
    ∃ f : X → X, route.Reflected (t.slot c) t.tip (S.toList.map t.slot)
      (t.internal n) (t.ends n) f ∧
      ∃ v : Table S n, v.tip = t.slot c ∧ v.slot = f ∘ t.slot ∧
        (∀ x ∈ S, Prior Q x c → v.slot x = t.slot x) ∧ ∀ x ∈ S, v.slot x ≤ t.slot x := by
  obtain ⟨f,r⟩ := batch fair (t.last c hc) (S.toList.map t.slot) (by
    intro a h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact (t.last _ (Finset.mem_toList.mp hx)).lt) (t.internal n) (by
      intro e h
      obtain ⟨x,hx,y,hy,l,rfl⟩ := t.mem.mp h
      exact ⟨reduce (Nat.le_succ n) (t.inner x hx y hy l),(t.last y hy).lt⟩) (t.ends n) (by
        intro e h
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
        exact ⟨reduce (Nat.le_succ n) (t.last x (Finset.mem_toList.mp hx)),
          0,fun _ _ => prices (Nat.lt_succ_self n)⟩)
  have point (x) (h : x ∈ S) : t.slot x ∈ S.toList.map t.slot :=
    List.mem_map.mpr ⟨x,Finset.mem_toList.mpr h,rfl⟩
  let v : Table S n := {
    slot := f ∘ t.slot
    tip := t.slot c
    inner := fun x hx y hy l => r.edges (t.slot x,t.slot y,bill n)
      (t.mem.mpr ⟨x,hx,y,hy,l,rfl⟩)
    last := fun x hx => r.terminal (t.slot x,bill n)
      (List.mem_map.mpr ⟨x,Finset.mem_toList.mpr hx,rfl⟩) }
  exact ⟨f,r,v,rfl,rfl,fun x h l => r.fixed _ (point _ h) (t.inner x h c hc l).lt,
    fun x h => r.left _ (point _ h)⟩
end Table

#print axioms table
#print axioms Table.reflect
end R5KWideTransfer
