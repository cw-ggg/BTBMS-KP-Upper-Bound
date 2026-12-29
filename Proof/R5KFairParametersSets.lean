import R5KFairParametersModel

/-! Closure of the actual columns and bounds on the graphs they contain. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairParameters
open R5KFairCompile Function R5KLogic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic

def Tame (s : Set Obj) := ∃ l : Finset Lane, (s \ lanes l).Finite ∧ (lanes l \ s).Finite

variable {w : World} {s t : Set Obj}

theorem finite_tame (h : s.Finite) : Tame s := ⟨∅,h.sdiff,by simp⟩

theorem boundary (x : Obj) : (col x \ lanes (row x).1).Finite ∧ (lanes (row x).1 \ col x).Finite := by
  have fin := (row x).2.finite_toSet
  refine ⟨fin.subset (fun _ h => h.1.mpr h.2),fin.subset ?_⟩
  intro y h
  by_contra no
  exact h.2 ⟨fun m => (no m).elim,fun p => (p h.1).elim⟩

theorem columns (x : Obj) : Tame (col x) := ⟨_,boundary x⟩

theorem represent (tame : Tame s) (ready : ∀ x ∈ s, Avail w x) :
    ∃ y, Avail w y ∧ ∀ x, member x y ↔ x ∈ s := by
  obtain ⟨l,h,g⟩ := tame
  let f := h.union g
  refine ⟨code (l,f.toFinset),?_,fun x => ?_⟩
  · rw [data_iff,row_code,data]
    have act (k) (m : k ∈ l) : Active w k := by
      obtain ⟨i,h⟩ := (avoid k g).exists
      have u : tower k i ∈ s := Classical.byContradiction fun e => h ⟨⟨k,m,i,rfl⟩,e⟩
      exact (tower_avail _ _).mp (ready _ u)
    intro x m
    rcases Finset.mem_union.mp m with a|b
    · obtain ⟨k,r,j⟩ := Finset.mem_biUnion.mp a; exact act k r x (in_params.mp j)
    rcases f.mem_toFinset.mp b with t|⟨⟨k,r,i,rfl⟩,_⟩
    · exact ready _ t.1
    exact (tower_avail _ _).mpr (act k r)
  simp only [member,row_code,Set.Finite.mem_toFinset,Set.mem_union,Set.mem_sdiff]; tauto

theorem pairing {x y : Obj} (a : Avail w x) (b : Avail w y) :
    ∃ z, Avail w z ∧ Graph.Double rel z x y := by
  obtain ⟨z,c,h⟩ := represent (w := w) (finite_tame (Set.Finite.insert x (Set.finite_singleton y)))
    (fun _ m => by rcases m with rfl|rfl <;> assumption)
  exact ⟨z,c,h⟩

def join (a : Obj) : Set Obj := {x | ∃ y, member y a ∧ member x y}

theorem Tame.union (a : Tame s) (b : Tame t) : Tame (s ∪ t) := by
  obtain ⟨l,u,v⟩ := a
  obtain ⟨k,d,e⟩ := b
  have eq : lanes (l ∪ k) = lanes l ∪ lanes k := by
    ext; simp [lanes,or_and_right,exists_or]
  refine ⟨l ∪ k,?_⟩; rw [eq]
  constructor
  · apply (u.union d).subset
    intro x; simp only [Set.mem_union,Set.mem_sdiff]; tauto
  apply (v.union e).subset
  intro x; simp only [Set.mem_union,Set.mem_sdiff]; tauto

theorem tame_union {α : Type} {u : Set α} (f : u.Finite) {g : α → Set Obj}
    (h : ∀ i ∈ u, Tame (g i)) : Tame (⋃ i ∈ u, g i) := by
  induction u,f using Set.Finite.induction_on with
  | empty => simp; exact finite_tame Set.finite_empty
  | @insert x u _ _ ih =>
    rw [Set.biUnion_insert]
    exact (h x (Set.mem_insert x _)).union (ih (fun i m => h i (Set.mem_insert_of_mem _ m)))

theorem layer_one (k : Lane) : lanes {k} = layer k := by ext; simp [lanes]

theorem restrict_lane {k : Lane} (h : (layer k \ s).Finite) : Tame (s ∩ layer k) := by
  refine ⟨{k},?_⟩; rw [layer_one]
  exact ⟨Set.finite_empty.subset (fun _ m => (m.2 m.1.2).elim),
    h.subset fun _ m => ⟨m.1, fun g => m.2 ⟨g,m.1⟩⟩⟩

theorem decompose {g : Obj → Set Obj} (t : Tame s) (f : ∀ x ∈ s, Tame (g x))
    (a : ∀ k, (layer k \ s).Finite → Tame (⋃ x ∈ s ∩ layer k, g x)) : Tame (⋃ x ∈ s, g x) := by
  obtain ⟨l,u,v⟩ := t
  have e : (⋃ x ∈ s, g x) = (⋃ x ∈ s \ lanes l, g x) ∪
      ⋃ k ∈ (↑l : Set Lane), ⋃ x ∈ s ∩ layer k, g x := by
    ext x
    simp only [Set.mem_iUnion,Set.mem_union,Set.mem_inter_iff,Set.mem_sdiff,lanes,
      Set.mem_ofPred_eq,Finset.mem_coe]
    grind
  rw [e]
  exact (tame_union u (fun _ m => f _ m.1)).union (tame_union l.finite_toSet
    (fun k m => a k (v.subset fun _ j => ⟨⟨k,m,j.1⟩,j.2⟩)))

theorem wrap_image (c : Option Obj) (t : Tame s) : Tame (wrap c '' s) := by
  rw [Set.image_eq_iUnion]
  apply decompose t (fun _ _ => finite_tame (Set.finite_singleton _))
  intro k fin
  refine ⟨{c::k},?_⟩; rw [layer_one]
  constructor
  · apply Set.finite_empty.subset
    rintro x ⟨h,u⟩
    obtain ⟨_,⟨_,⟨i,rfl⟩⟩,rfl⟩ := Set.mem_iUnion₂.mp h
    exact (u ⟨i,rfl⟩).elim
  apply (fin.image (wrap c)).subset
  rintro _ ⟨⟨i,rfl⟩,u⟩
  exact ⟨_,⟨⟨i,rfl⟩,fun m => u (Set.mem_biUnion ⟨m,⟨i,rfl⟩⟩ rfl)⟩,rfl⟩

theorem tame_join (a : Obj) : Tame (join a) := by
  have e : join a = ⋃ x ∈ col a, col x := by ext; simp [join,col]
  rw [e]
  apply decompose (columns a) (fun x _ => columns x)
  intro k fin
  cases k with
  | nil =>
    have t : (⋃ x ∈ col a ∩ layer [], col x) = col (atom 0) := by
      ext x; constructor
      · intro m
        obtain ⟨_,⟨_,⟨i,rfl⟩⟩,r⟩ := Set.mem_iUnion₂.mp m
        obtain ⟨j,_,e⟩ := (num_mem _ i).mp r; exact (omega_iff _).mpr ⟨j,e⟩
      intro m
      obtain ⟨i,rfl⟩ := (omega_iff _).mp m
      obtain ⟨k,bnd⟩ := (fin.preimage (tower_inj []).injOn).bddAbove
      let j := k+i+1
      have r : tower [] j ∈ col a := by
        by_contra no
        have := bnd (show j ∈ tower [] ⁻¹' (layer [] \ col a) from ⟨⟨_,rfl⟩,no⟩)
        unfold j at this; omega
      exact Set.mem_biUnion ⟨r,⟨_,rfl⟩⟩ ((num_mem _ j).mpr ⟨i,by unfold j; omega,rfl⟩)
    rw [t]; exact columns _
  | cons c k =>
    refine ⟨{k},?_⟩; rw [layer_one]
    constructor
    · apply c.toFinset.finite_toSet.subset
      rintro x ⟨h,u⟩
      obtain ⟨_,⟨_,⟨i,rfl⟩⟩,m⟩ := Set.mem_iUnion₂.mp h
      exact Option.mem_toFinset.mpr (((wrap_mem _ _ _).mp m).resolve_left (fun e => u ⟨i,e.symm⟩))
    apply (fin.preimage (wrap_inj c).injOn).subset
    rintro _ ⟨⟨i,rfl⟩,u⟩
    exact ⟨⟨i,rfl⟩,fun m => u (Set.mem_biUnion ⟨m,⟨i,rfl⟩⟩ ((wrap_mem _ _ _).mpr (.inl rfl)))⟩

theorem unionSet {a : Obj} (h : Avail w a) :
    ∃ z, Avail w z ∧ ∀ t, member t z ↔ ∃ x, member x a ∧ member t x :=
  represent (tame_join a) (fun _ ⟨_,m,p⟩ => down (down h m) p)


noncomputable def path : Lane → Obj → Obj
  | [], x => x
  | c::p, x => wrap c (path p x)

theorem path_image (p : Lane) (h : Tame s) : Tame (path p '' s) := by
  induction p with
  | nil => exact (show path [] = id by rfl) ▸ (by simpa using h : Tame (id '' s))
  | cons c p ih =>
    have a := wrap_image c ih
    rw [Set.image_image] at a; exact a

theorem path_avail {p : Lane} {x : Obj} (a : Active w p) (b : Avail w x) : Avail w (path p x) := by
  induction p with
  | nil => exact b
  | cons c p h =>
    exact wrap_avail.mpr ⟨h (fun y m => a y (List.mem_cons_of_mem _ m)),
      fun y e => a y (List.mem_cons.mpr (.inl e.symm))⟩

variable {a z : Obj} {p : Lane} {v : World} {q : ℕ}
open R5KLowerRestart.FairRun (X)

def Image (a z : Obj) (p : Lane) : Prop := ∀ y, member y z ↔ ∃ x, member x a ∧ path p x = y

theorem family (u : Avail w a) (b : Active w p) : ∃ z, Avail w z ∧ Image a z p := by
  apply represent (path_image p (columns a))
  rintro _ ⟨x,m,rfl⟩; exact path_avail b (down u m)

theorem path_shift {f : X → X} (k : Keep w v q f) (b : Active w p) (u : Avail w a) :
    shift f (path p a) = path (liftPath f p) (shift f a) := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    rw [path,wrap_shift k (path_avail b u),ih (fun x m => b x (List.mem_cons_of_mem _ m))]; rfl

theorem Image.move {f : X → X} (e : Image a z p) (k : Keep w v q f)
    (u : Avail w a) (h : Avail w z) (b : Active w p) :
    Image (shift f a) (shift f z) (liftPath f p) := by
  intro y
  constructor
  · intro m
    obtain ⟨t,r,rfl⟩ := back k h m
    obtain ⟨x,j,rfl⟩ := (e _).mp r
    exact ⟨_,(stable k (down u j) u).mpr j,(path_shift k b (down u j)).symm⟩
  rintro ⟨x,m,rfl⟩
  obtain ⟨x,t,rfl⟩ := back k u m
  rw [← path_shift k b (down u t)]
  exact (stable k (path_avail b (down u t)) h).mpr ((e _).mpr ⟨_,t,rfl⟩)

theorem path_acc {x : Obj} (u : Acc member x) (b : ∀ t, some t ∈ p → Acc member t) :
    Acc member (path p x) := by
  induction p with
  | nil => exact u
  | cons c p ih =>
    apply Acc.intro; intro y m
    rcases (wrap_mem _ _ _).mp m with rfl|e
    · exact ih (fun t r => b t (List.mem_cons_of_mem _ r))
    exact b y (List.mem_cons.mpr (.inl e.symm))

theorem Image.acc (e : Image a z p) (u : Acc member a) (b : ∀ t, some t ∈ p → Acc member t) :
    Acc member z := by
  apply Acc.intro; intro y m
  obtain ⟨x,r,rfl⟩ := (e y).mp m
  exact path_acc (u.inv r) b

theorem shift_acc {f : X → X} (k : Keep w v q f) (u : Avail w a) (h : Acc member a) :
    Acc member (shift f a) := by
  induction h with
  | intro x _ ih =>
    apply Acc.intro; intro y m
    obtain ⟨t,r,rfl⟩ := back k u m
    exact ih t r (down u r)

theorem movable_family (u : Avail w a) (b : Active w p) :
    ∃ z, Avail w z ∧ Image a z p ∧ ∀ v f q, Keep w v q f →
      Avail v (shift f z) ∧ Image (shift f a) (shift f z) (liftPath f p) ∧
      (Acc member a → (∀ t, some t ∈ p → Acc member t) → Acc member (shift f z)) := by
  obtain ⟨z,h,e⟩ := family u b
  exact ⟨z,h,e,fun _ _ _ k => ⟨available k h,e.move k u h b,fun r j => shift_acc k h (e.acc r j)⟩⟩

end R5KFairParameters
