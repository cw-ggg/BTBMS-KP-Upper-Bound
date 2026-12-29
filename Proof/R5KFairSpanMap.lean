import R5KFairAudit

/-! Transfer the old numerical game through a partial order embedding. Only
numbers in the indicated domain are kept. The physical names are untouched. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairSpan
open R5KLowerGap R5KFairCompile R5KWorlds R5KLowerRestart.FairRun OmegaY.PTO.Gap

structure Segment (Q P : Declared.Order) where
  dom : ℕ → Prop
  map : ℕ → ℕ
  inj : Set.InjOn map {i | dom i}
  mono : ∀ {i j}, dom i → dom j → Q.full.lt i j → P.full.lt (map i) (map j)

namespace Segment
open scoped Classical
variable {Q P : Declared.Order} (s : Segment Q P) {ρ : Valuation} {o : OrderD}
  {w v : World} {f : X → X} {x : X} {i : ℕ}

def vals (ρ : Valuation) (y : ℕ) := if h : ∃ j, s.dom j ∧ s.map j = y then ρ h.choose else 0

def world (w : World) : World := { w with A := (w.A.filter s.dom).image s.map }

theorem val_eq (m : s.dom i) : s.vals ρ (s.map i) = ρ i := by
  have h : ∃ j, s.dom j ∧ s.map j = s.map i := ⟨i,m,rfl⟩
  rw [vals,dif_pos h,s.inj h.choose_spec.1 m h.choose_spec.2]

theorem mem (m : s.dom i) : s.map i ∈ (s.world w).A ↔ i ∈ w.A := by
  constructor
  · intro h
    obtain ⟨j,g,e⟩ := Finset.mem_image.mp h
    obtain ⟨a,b⟩ := Finset.mem_filter.mp g
    rwa [← s.inj b m e]
  intro h
  exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨h,m⟩)

theorem lose (l : Lose o ρ w) : Lose o (s.vals ρ) (s.world w) := by
  intro i m
  obtain ⟨j,g,rfl⟩ := Finset.mem_image.mp m
  obtain ⟨a,b⟩ := Finset.mem_filter.mp g
  rw [s.val_eq b]; exact l _ a

theorem out {y : ℕ} (l : Lose o (s.vals ρ) v) (m : y ∈ v.A) : ∃ j, s.dom j ∧ s.map j = y := by
  have h := l _ m
  rw [vals] at h
  split at h
  · assumption
  exact (not_lt_of_ge bot_le h).elim

theorem forward (t : Future w v x f) : Future (s.world w) (s.world v) x f := by
  refine ⟨⟨t.mem,t.mono,t.left,?_,t.reg,t.inside⟩,t.pivot,t.short,t.terminal⟩
  intro i h
  obtain ⟨j,g,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨a,b⟩ := Finset.mem_filter.mp g
  exact (s.mem b).mpr (t.nums a)

theorem back (l : Lose o ρ w) (t : Future (s.world w) v x f) (k : Lose o (s.vals ρ) v) :
    ∃ u, Future w u x f ∧ Lose o ρ u ∧ s.world u = v := by
  choose g spec using fun y : {i // i ∈ v.A} => s.out k y.property
  let u := { v with A := w.A ∪ v.A.attach.image g }
  have inc : v.d ≤ w.d := t.lt.le
  have old : Lose o ρ { v with A := w.A } := l.down inc rfl
  refine ⟨u,⟨⟨t.mem,t.mono,t.left,Finset.subset_union_left,t.reg,t.inside⟩,
    t.pivot,t.short,t.terminal⟩,?_,?_⟩
  · intro i m
    rcases Finset.mem_union.mp m with z|z
    · exact old _ z
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp z
    have a := k _ y.property
    rwa [← (spec y).2,s.val_eq (spec y).1] at a
  have e : (u.A.filter s.dom).image s.map = v.A := by
    ext i; constructor
    · intro h
      obtain ⟨j,b,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨a,d⟩ := Finset.mem_filter.mp b
      rcases Finset.mem_union.mp a with z|z
      · exact t.nums ((s.mem d).mpr z)
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp z
      rw [(spec y).2]; exact y.property
    intro m
    let y : {j // j ∈ v.A} := ⟨i,m⟩
    exact Finset.mem_image.mpr ⟨g y,Finset.mem_filter.mpr ⟨Finset.mem_union_right _
      (Finset.mem_image_of_mem g (Finset.mem_attach v.A y)),(spec y).1⟩,(spec y).2⟩
  unfold world; rw [e]

variable {B C : Body} {b : Bool} {a a' : NumF}

abbrev Fwd (B C : Body) (o : OrderD) (ρ : Valuation) (b : Bool) (a a' : NumF) :=
  ∀ {w}, Lose o ρ w → At B o ρ w b a → At C o (s.vals ρ) (s.world w) b a'
abbrev Rev (B C : Body) (o : OrderD) (ρ : Valuation) (b : Bool) (a a' : NumF) :=
  ∀ {w}, Lose o ρ w → At C o (s.vals ρ) (s.world w) b a' → At B o ρ w b a

abbrev Act (B : Body) (o : OrderD) (ρ : Valuation) (w : World) (b : Bool) (a : NumF) :=
  duty B w (H B o ρ w) (.num b a)

theorem send (e : a.depth = a'.depth)
    (h : ∀ {w}, Lose o ρ w → Act B o ρ w b a → Act C o (s.vals ρ) (s.world w) b a') :
    s.Fwd B C o ρ b a a' := by
  intro w l t
  obtain ⟨x,m,r,k,g⟩ := holds.mp t
  have eq : fee (.num b a') = fee (.num b a) := by cases b <;> simp [fee,depth,e,positive]
  rw [At,holds,eq]
  refine ⟨x,m,r,k,?_⟩
  intro v f j p
  obtain ⟨u,z,c,rfl⟩ := s.back l j p
  exact h c (g u f z c)

theorem pull (e : a.depth = a'.depth)
    (h : ∀ {w}, Lose o ρ w → Act C o (s.vals ρ) (s.world w) b a' → Act B o ρ w b a) :
    s.Rev B C o ρ b a a' := by
  intro w _ t
  obtain ⟨x,m,r,k,g⟩ := holds.mp t
  have eq : fee (.num b a) = fee (.num b a') := by cases b <;> simp [fee,depth,e,positive]
  rw [At,holds,eq]
  exact ⟨x,m,r,k,fun _ f j p => h p (g _ f (s.forward j) (s.lose p))⟩

theorem sendNeg (e : a.depth = a'.depth) (h : s.Rev B C o ρ true a a') :
    s.Fwd B C o ρ false a a' := s.send (b:=false) e fun l x y => x (h l y)

theorem pullNeg (e : a.depth = a'.depth) (h : s.Fwd B C o ρ true a a') :
    s.Rev B C o ρ false a a' := s.pull (b:=false) e fun l x y => x (h l y)

theorem forced (h : ∀ {v}, Lose o ρ v → Act B o ρ v true a) (l : Lose o ρ w)
    (neg : At B o ρ w false a) : False := by
  obtain ⟨x,m,_,e,g⟩ := holds.mp neg
  have lt : fee (.num true a) < fee (.num false a) := by simp [fee,depth,positive]
  obtain ⟨v,f,y,t,j,_⟩ := freshAt m e lt
  have lv := l.down t.lt.le t.same
  apply g _ _ j lv
  exact holds.mpr ⟨y,t.memx,t.registered,t.edge,fun _ _ _ p => h p⟩

theorem numSend (m : s.dom i) : s.Fwd B C o ρ true (.num i) (.num (s.map i)) := by
  refine s.send ?_ ?_
  · rfl
  exact fun _ h => (s.mem m).mpr h

theorem numPull (m : s.dom i) : s.Rev B C o ρ true (.num i) (.num (s.map i)) := by
  refine s.pull ?_ ?_
  · rfl
  exact fun _ h => (s.mem m).mp h

open NumF (least excludes noneLeast)

theorem sendTest {p q : Prop} (h : q → p) : s.Fwd B C o ρ false (.test p) (.test q) := by
  refine s.sendNeg ?_ ?_
  · rfl
  refine s.pull ?_ ?_
  · rfl
  exact fun _ => h

def Closed := ∀ {i j}, s.dom j → Q.full.lt i j → s.dom i

def first (D : ℕ → Prop) : NumF :=
  .all 1 fun y => .imp (.num y) (.test (¬D y))

def reject (D : ℕ → Prop) (j : ℕ) : NumF :=
  .imp (.num j) (.imp (first D) (.test False))

variable {D : ℕ → Prop}

theorem leastPull (m : s.dom i) (low : ∀ y, D y → s.dom y ∧ Q.full.lt y i) : s.Rev B C o ρ true (first D) (least P (s.map i)) := by
  refine s.pull ?_ ?_
  · rfl
  intro w l a y no
  by_cases r : s.dom y
  · apply a (s.map y)
    refine s.sendNeg (a:=.imp (.num y) (.test (¬ D y)))
      (a':=.imp (.num (s.map y)) (.test (¬ P.full.lt (s.map y) (s.map i)))) rfl ?_ l no
    refine s.pull ?_ ?_
    · rfl
    intro u k t num neg
    exact t (s.numSend r k num) (s.sendTest (fun h z => h (s.mono r m (low y z).2)) k neg)
  have ok : ¬ D y := fun lt => r ((low y lt).1)
  refine forced ?_ l no
  intro v k _ neg
  exact forced (a:=.test (¬D y)) (fun _ => ok) k neg

theorem excludesSend (m : s.dom i) (low : ∀ y, D y → s.dom y ∧ Q.full.lt y i) : s.Fwd B C o ρ true (reject D i) (excludes P (s.map i)) := by
  refine s.send ?_ ?_
  · rfl
  intro w l a num neg
  apply a (s.numPull m l num)
  refine s.pullNeg (a:=.imp (first D) (.test False))
    (a':=.imp (least P (s.map i)) (.test False)) rfl ?_ l neg
  refine s.send ?_ ?_
  · rfl
  intro u k t least' neg'
  apply t (s.leastPull m low k least')
  exact s.pullNeg (a:=.test False) (a':=.test False) rfl (s.send rfl (fun _ h => h)) k neg'

theorem noneSend (cl : s.Closed) : s.Fwd B C o ρ true (noneLeast Q) (noneLeast P) := by
  refine s.send ?_ ?_
  · rfl
  intro w l a y neg
  by_cases h : ∃ i, s.dom i ∧ s.map i = y
  · obtain ⟨i,m,rfl⟩ := h
    exact a i (s.pullNeg (a:=excludes Q i) (a':=excludes P (s.map i)) rfl (s.excludesSend (D:=fun y => Q.full.lt y i) m (fun _ z => ⟨cl m z,z⟩)) l neg)
  refine forced ?_ (s.lose l) neg
  intro v k n _
  exact h (s.out k (member k n))

/-- Neither the old support nor the endpoint nor the payment changes. -/
theorem core {L k : ℕ} (cl : s.Closed) (C : Body) (m : s.dom i) (c : Core B o ρ Q i L w) (p : Pay w k) :
    Core C o (s.vals ρ) P (s.map i) L (s.world w) ∧ Pay (s.world w) k :=
  ⟨⟨s.lose c.lose,c.len,s.numSend m c.lose c.num,s.noneSend cl c.lose c.bad⟩,p⟩

#print axioms core
end Segment
end R5KFairSpan
