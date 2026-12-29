import R5KFairBoundaryShape

/-! Fold every number at or above a paid marker onto that marker. The
resulting valuation admits any finite subset of the entire tail at once. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairBoundary
open R5KLowerGap R5KWorlds R5KFairCompile R5KFairAudit R5KFairSpan
open R5KLowerRestart.FairRun (X)
open OmegaY.PTO.Gap Ordinal
open scoped Classical
variable {o : OrderD} {Q : Declared.Order} {ρ : Valuation} {w v : World} {x : X} {f : X → X}
  {i j k n : ℕ}

namespace Fold

def clip (Q : Declared.Order) (i y : ℕ) := if rank Q y < rank Q i then y else i

theorem low (Q : Declared.Order) (i y : ℕ) : rank Q (clip Q i y) ≤ rank Q i := by
  unfold clip; split; exact le_of_lt (by assumption); exact le_rfl

theorem down (Q : Declared.Order) (i y : ℕ) : rank Q (clip Q i y) ≤ rank Q y := by
  unfold clip; split; exact le_rfl; exact le_of_not_gt (by assumption)

theorem fixed (l : rank Q j ≤ rank Q i) : clip Q i j = j := by
  letI := Q.full.wo
  rcases l.lt_or_eq with l|l
  · exact if_pos l
  obtain rfl := (typein_inj Q.full.lt).mp l
  simp [clip]

def world (Q : Declared.Order) (i : ℕ) (w : World) := {w with A := w.A.image (clip Q i)}

theorem lose (l : Lose o (ρ ∘ clip Q i) w) : Lose o ρ (world Q i w) := by
  intro j h
  obtain ⟨y,m,rfl⟩ := Finset.mem_image.mp h
  exact l y m

theorem forward (Q : Declared.Order) (i : ℕ) (h : Future w v x f) :
    Future (world Q i w) (world Q i v) x f :=
  ⟨⟨h.mem,h.mono,h.left,Finset.image_mono _ h.nums,h.reg,h.inside⟩,h.pivot,h.short,h.terminal⟩

/-- The valuation has been restricted to the segment ending at i. -/
def Short (Q : Declared.Order) (i : ℕ) (ρ : Valuation) := ∀ y, rank Q i < rank Q y → ρ y = 0

theorem back (s : Short Q i ρ) (h : Future (world Q i w) v x f) (l : Lose o ρ v) :
    ∃ u, Future w u x f ∧ Lose o (ρ ∘ clip Q i) u ∧ world Q i u = v := by
  have eq (j : ℕ) (m : j ∈ v.A) : clip Q i j = j := by
    apply fixed; by_contra! high
    exact (l j m).not_ge ((s _ high).le.trans bot_le)
  let u := {v with A := w.A ∪ v.A}
  have a : (world Q i u).A = v.A := by
    ext j; constructor
    · intro b
      obtain ⟨y,t,rfl⟩ := Finset.mem_image.mp b
      rcases Finset.mem_union.mp t with k|k
      · exact h.nums (Finset.mem_image_of_mem _ k)
      rwa [eq y k]
    intro m; exact Finset.mem_image.mpr ⟨_,Finset.mem_union_right _ m,eq j m⟩
  refine ⟨u,⟨⟨h.mem,h.mono,h.left,Finset.subset_union_left,h.reg,h.inside⟩,
    h.pivot,h.short,h.terminal⟩,fun j m => l _ (a ▸ Finset.mem_image_of_mem _ m : clip Q i j ∈ v.A),?_⟩
  change (w.A ∪ v.A).image (clip Q i) = v.A at a
  unfold u world; rw [a]

variable {b : Bool} {p q : NumF}
abbrev Act (o : OrderD) (ρ : Valuation) (w : World) (b : Bool) (p : NumF) :=
  duty emptyB w (H emptyB o ρ w) (.num b p)
abbrev Send (Q : Declared.Order) (i : ℕ) (o : OrderD) (ρ : Valuation) (b : Bool) (p q : NumF) :=
  ∀ {w}, Lose o (ρ ∘ clip Q i) w → At emptyB o ρ (world Q i w) b p → At emptyB o (ρ ∘ clip Q i) w b q
abbrev Pull (Q : Declared.Order) (i : ℕ) (o : OrderD) (ρ : Valuation) (b : Bool) (p q : NumF) :=
  ∀ {w}, Lose o (ρ ∘ clip Q i) w → At emptyB o (ρ ∘ clip Q i) w b q → At emptyB o ρ (world Q i w) b p

theorem send (e : p.depth = q.depth)
    (g : ∀ {w}, Lose o (ρ ∘ clip Q i) w → Act o ρ (world Q i w) b p → Act o (ρ ∘ clip Q i) w b q) :
    Send Q i o ρ b p q := by
  intro w _ t
  obtain ⟨y,m,r,k,h⟩ := holds.mp t
  have eq : fee (.num b q) = fee (.num b p) := by cases b <;> simp [fee,depth,e,positive]
  rw [At,holds,eq]
  exact ⟨y,m,r,k,fun _ f j l => g l (h _ f (forward Q i j) (lose l))⟩

theorem pull (s : Short Q i ρ) (e : p.depth = q.depth)
    (g : ∀ {w}, Lose o (ρ ∘ clip Q i) w → Act o (ρ ∘ clip Q i) w b q → Act o ρ (world Q i w) b p) :
    Pull Q i o ρ b p q := by
  intro w _ t
  obtain ⟨y,m,r,k,h⟩ := holds.mp t
  have eq : fee (.num b p) = fee (.num b q) := by cases b <;> simp [fee,depth,e,positive]
  rw [At,holds,eq]
  refine ⟨y,m,r,k,?_⟩
  intro v f j l
  obtain ⟨u,z,c,rfl⟩ := back s j l
  exact g c (h u f z c)

theorem sendNeg (e : p.depth = q.depth) (a : Pull Q i o ρ true p q) : Send Q i o ρ false p q :=
  send (b:=false) e fun l x y => x (a l y)

theorem pullNeg (s : Short Q i ρ) (e : p.depth = q.depth) (a : Send Q i o ρ true p q) :
    Pull Q i o ρ false p q := pull (b:=false) s e fun l x y => x (a l y)

theorem num (a : rank Q k < rank Q i) : Send Q i o ρ true (.num k) (.num k) := by
  refine send rfl ?_
  intro w _ m
  obtain ⟨y,b,e⟩ := Finset.mem_image.mp (show k ∈ w.A.image (clip Q i) from m)
  unfold clip at e; split at e
  · rwa [← e]
  exact (a.ne (congrArg (rank Q) e.symm)).elim

open NumF (least excludes noneLeast)
theorem leastPull (s : Short Q i ρ) (j : ℕ) :
    Pull Q i o ρ true (least Q (clip Q i j)) (least Q j) := by
  refine pull (p:=least Q (clip Q i j)) (q:=least Q j) (b:=true) (o:=o) s rfl ?_
  intro w l a y no
  letI := Q.full.wo
  by_cases h : Q.full.lt y (clip Q i j)
  · have e := (typein_lt_typein Q.full.lt).mpr h
    have k : Q.full.lt y j := (typein_lt_typein _).mp (e.trans_le (down Q i j))
    apply a y
    refine sendNeg (p:=.imp (.num y) (.test (¬Q.full.lt y (clip Q i j))))
      (q:=.imp (.num y) (.test (¬Q.full.lt y j))) rfl ?_ l no
    refine pull s ?_ ?_
    · rfl
    intro u z t m neg
    apply t (num (e.trans_le (low Q i j)) z m)
    exact sendNeg (p:=.test (¬Q.full.lt y (clip Q i j))) (q:=.test (¬Q.full.lt y j)) rfl
      (pull (p:=.test (¬Q.full.lt y (clip Q i j))) (q:=.test (¬Q.full.lt y j)) s rfl (fun _ a => (a k).elim)) z neg
  refine Segment.forced ?_ (lose l) no
  intro v k _ neg
  exact Segment.forced (a:=.test (¬Q.full.lt y (clip Q i j))) (fun _ => h) k neg

theorem bad (s : Short Q i ρ) : Send Q i o ρ true (noneLeast Q) (noneLeast Q) := by
  refine send rfl ?_
  intro w l a j neg
  apply a (clip Q i j)
  refine pullNeg (p:=excludes Q (clip Q i j)) (q:=excludes Q j) s rfl ?_ l neg
  refine send ?_ ?_
  · rfl
  intro v k t m h
  have b : Pull Q i o ρ true (.num (clip Q i j)) (.num j) := by
    refine pull s ?_ ?_
    · rfl
    exact fun _ x => Finset.mem_image_of_mem _ x
  apply t (b k m)
  refine pullNeg (p:=.imp (least Q (clip Q i j)) (.test False)) (q:=.imp (least Q j) (.test False)) s rfl ?_ k h
  refine send ?_ ?_
  · rfl
  intro u d f y g
  exact f (leastPull s j d y) (pullNeg (p:=.test False) (q:=.test False) s rfl
    (send rfl (fun _ h => h)) d g)

theorem shorten (h : Charged o n Q i) :
    ∃ ρ w, Short Q i ρ ∧ Core emptyB o ρ Q i 5 w ∧ Pay w n := by
  letI := Q.full.wo
  let s : Segment Q Q := ⟨fun y => rank Q y ≤ rank Q i,id,Set.injOn_id _,
    fun _ _ a => a⟩
  have cl : s.Closed := fun h l => by
    exact ((typein_lt_typein _).mpr l).le.trans h
  obtain ⟨ρ,w,c,p⟩ := h
  refine ⟨_,_,?_,s.core cl emptyB (show s.dom i from le_rfl) c p⟩
  intro y high
  rw [Segment.vals,dif_neg]
  rintro ⟨j,a,rfl⟩; exact high.not_ge a

def Flat (Q : Declared.Order) (i : ℕ) (ρ : Valuation) :=
  ∀ j, rank Q i ≤ rank Q j → ρ j = ρ i

theorem flatten (h : Charged o n Q i) :
    ∃ ρ w, Flat Q i ρ ∧ Core emptyB o ρ Q i 5 w ∧ Pay w n := by
  obtain ⟨ρ,w,s,c,p⟩ := shorten h
  have a {y : ℕ} (m : y ∈ w.A) : clip Q i y = y := by
    apply fixed; by_contra! l
    exact (c.lose y m).not_ge ((s _ l).le.trans bot_le)
  have eq : world Q i w = w := by
    unfold world; rw [Finset.image_congr (f:=clip Q i) (g:=id) (fun _ m => a m),Finset.image_id]
  have loss : Lose o (ρ ∘ clip Q i) w := fun y m => by
    rw [Function.comp_apply,a m]; exact c.lose _ m
  refine ⟨_,w,?_,⟨loss,le_rfl,?_,bad s loss (by rw [eq]; exact c.bad)⟩,p⟩
  · intro j l; simp [clip,l.not_gt]
  obtain ⟨y,m,r,k,_⟩ := holds.mp c.num
  exact holds.mpr ⟨y,m,r,k,fun _ _ u _ => u.nums (member c.lose c.num)⟩

def extend (w : World) (S : Finset ℕ) : World := { w with A := w.A ∪ S }

theorem install (c : Core emptyB o ρ Q i 5 w) (a : Flat Q i ρ) (S : Finset ℕ)
    (sub : ∀ j ∈ S, rank Q i ≤ rank Q j) : Core emptyB o ρ Q i 5 (extend w S) := by
  have k : Keep w (extend w S) 14 id :=
    ⟨⟨fun h => h.1,fun _ _ h => h,fun _ => le_rfl,Finset.subset_union_left,le_rfl,
      fun _ _ _ h => h⟩,fun _ _ _ h => h⟩
  refine ⟨?_,le_rfl,c.num.carry k (show 1 < 14 by decide),c.bad.carry k (show 11 < 14 by decide)⟩
  intro j m
  rcases Finset.mem_union.mp m with t|t
  · exact c.lose j t
  rw [a j (sub _ t)]; exact c.lose i (member c.lose c.num)

#print axioms flatten
#print axioms install
end Fold
end R5KFairBoundary
