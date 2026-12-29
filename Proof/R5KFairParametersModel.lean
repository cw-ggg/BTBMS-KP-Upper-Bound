import R5KFairParametersCode
set_option autoImplicit false
noncomputable section
namespace R5KFairParameters
open R5KFairFamilies (letters rename rename_id rename_same closed pack)
open R5KFairCompile Function R5KLogic
open R5KLowerRestart.FairRun (X)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic

def code (r : Row X) : Obj := (row_surj r).choose
@[simp] theorem row_code (r : Row X) : row (code r) = r := (row_surj r).choose_spec

noncomputable def digits : ℕ → Finset Obj
  | 0 => ∅
  | n+1 => insert (code (∅,digits n)) (digits n)

/-- The original recursion agrees with the finite fold at every index.
The inverse row code is chosen by classical existence. -/
theorem digits_fold (i : ℕ) : digits i = (fun s : Finset Obj => insert (code (∅,s)) s)^[i] ∅ := by
  induction i with
  | zero => rfl
  | succ i ih => rw [digits,ih,Function.iterate_succ_apply']

def num (n : ℕ) := code (∅,digits n)
def W : Set Obj := Set.range num

theorem digit (x : Obj) (i : ℕ) : x ∈ digits i ↔ ∃ j < i, num j = x := by
  induction i with
  | zero => simp [digits]
  | succ i ih => rw [digits,Finset.mem_insert,ih,Nat.exists_lt_succ_right,or_comm]; simp [num,eq_comm]

theorem row_num (i : ℕ) : row (num i) = (∅,digits i) := row_code _

theorem num_ne (i j : ℕ) (l : i < j) : num i ≠ num j := by
  induction j using Nat.strong_induction_on generalizing i with
  | h j ih =>
    intro e
    have s := (digit _ j).mpr ⟨i,l,rfl⟩
    have u := congrArg row e
    rw [row_num,row_num,Prod.mk.injEq] at u
    rw [← u.2,digit] at s
    obtain ⟨a,h,t⟩ := s
    exact ih i l a h t

theorem num_inj : Injective num := by
  intro i j e
  exact le_antisymm (not_lt.mp (fun l => num_ne _ _ l e.symm)) (not_lt.mp (fun l => num_ne _ _ l e))

abbrev Lane := Path X

def wrap (c : Option Obj) (x : Obj) := code (∅,insert x c.toFinset)

noncomputable def tower : Lane → ℕ → Obj
  | [], i => num i
  | c::p, i => wrap c (tower p i)

def layer (p : Lane) := Set.range (tower p)
def lanes (s : Finset Lane) : Set Obj := {x | ∃ k ∈ s, x ∈ layer k}
def member (x y : Obj) := (x ∈ (row y).2 ↔ x ∉ lanes (row y).1)
def body : Body := fun _ _ => member
def rel : Relation Obj := fun _ => member
def col (y : Obj) : Set Obj := {x | member x y}

@[simp] theorem empty_lanes : lanes ∅ = ∅ := by ext; simp [lanes]

theorem num_mem (x : Obj) (i : ℕ) : member x (num i) ↔ ∃ j < i, num j = x := by
  simp [member,row_num,digit]

@[simp] theorem wrap_mem (x y : Obj) (c : Option Obj) : member y (wrap c x) ↔ y = x ∨ c = some y := by
  simp [member,wrap]

theorem wrap_inj (c : Option Obj) : Injective (wrap c) := by
  intro x y h
  have e := (wrap_mem x x c).mpr (.inl rfl)
  have d := (wrap_mem y y c).mpr (.inl rfl)
  rw [h,wrap_mem] at e; rw [← h,wrap_mem] at d
  grind

theorem tower_inj (p : Lane) : Injective (tower p) := by
  induction p with
  | nil => exact num_inj
  | cons a p h => exact (wrap_inj a).comp h

def Tail (P : ℕ → Prop) : Prop := ∃ n, ∀ i ≥ n, P i
variable {P Q : ℕ → Prop}
theorem Tail.mono (h : Tail P) (g : ∀ i, P i → Q i) : Tail Q := by
  obtain ⟨n,r⟩ := h; exact ⟨n,fun i l => g i (r i l)⟩
theorem Tail.and (h : Tail P) (g : Tail Q) : Tail (fun i => P i ∧ Q i) := by
  obtain ⟨n,r⟩ := h; obtain ⟨m,s⟩ := g
  exact ⟨max n m,fun i l => ⟨r i (by omega),s i (by omega)⟩⟩
theorem Tail.exists (h : Tail P) : ∃ i, P i := by
  obtain ⟨n,r⟩ := h; exact ⟨n,r n le_rfl⟩
theorem tail_all {α : Type} {s : Set α} {P : ℕ → α → Prop} (f : s.Finite)
    (h : ∀ x ∈ s, Tail (fun i => P i x)) : Tail (fun i => ∀ x ∈ s, P i x) := by
  induction s,f using Set.Finite.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x s _ _ ih =>
    apply ((h x (Set.mem_insert x _)).and (ih (fun y m => h y (Set.mem_insert_of_mem _ m)))).mono
    rintro i ⟨a,b⟩ y (rfl|m)
    · exact a
    exact b y m

theorem avoid (p : Lane) {S : Set Obj} (f : S.Finite) : Tail (fun i => tower p i ∉ S) := by
  obtain ⟨b,g⟩ := (f.preimage (tower_inj p).injOn).bddAbove
  exact ⟨b+1,fun _ h e => Nat.not_le.mpr h (g e)⟩

theorem small_num {i : ℕ} {x : Obj} {c : Option Obj} (e : num i = wrap c x) : i < 3 := by
  by_contra! h
  have q (j : ℕ) (l : j < 3) : num j = x ∨ c = some (num j) := by
    rw [← wrap_mem,← e,num_mem]; exact ⟨j,by omega,rfl⟩
  have a := q 0 (by decide); have b := q 1 (by decide); have d := q 2 (by decide)
  have := num_ne 0 1 (by decide); have := num_ne 0 2 (by decide); have := num_ne 1 2 (by decide)
  grind

theorem disjoint_tail (p q : Lane) :
    Tail (fun i => ∀ j, tower p i = tower q j → p = q ∧ i = j) := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => exact ⟨0,fun _ _ _ e => ⟨rfl,num_inj e⟩⟩
    | cons c q => exact ⟨3,fun _ l _ e => (l.not_gt (small_num e)).elim⟩
  | cons c p ih =>
    cases q with
    | nil =>
      apply (avoid (c::p) ((Set.finite_lt_nat 3).image num)).mono
      intro i h j e
      exact (h ⟨j,small_num e.symm,e.symm⟩).elim
    | cons d q =>
      apply ((ih q).and ((avoid p c.toFinset.finite_toSet).and (avoid p d.toFinset.finite_toSet))).mono
      rintro i ⟨h,a,b⟩ j e
      simp only [Finset.mem_coe,Option.mem_toFinset] at a b
      rw [tower,tower] at e
      have u (x) := (wrap_mem (tower p i) x c).symm.trans ((congrArg (member x) e).to_iff.trans
        (wrap_mem (tower q j) x d))
      have r := h j (((u _).mp (.inl rfl)).resolve_right b)
      obtain ⟨rfl,rfl⟩ := r
      have eq : c = d := by
        cases c <;> cases d
        · rfl
        · rename_i z; specialize u z; grind
        · rename_i z; specialize u z; grind
        rename_i x y; specialize u x; grind
      exact ⟨by rw [eq],rfl⟩

theorem lane_tail (p : Lane) (s : Finset Lane) :
    Tail (fun i => tower p i ∈ lanes s ↔ p ∈ s) := by
  have r : Tail (fun i => ∀ q ∈ s, ∀ j, tower p i = tower q j → p = q ∧ i = j) :=
    tail_all s.finite_toSet fun q _ => disjoint_tail p q
  apply r.mono; intro i h
  exact ⟨fun ⟨q,m,j,e⟩ => (h q m j e.symm).1.symm ▸ m,fun m => ⟨p,m,i,rfl⟩⟩

theorem member_tail (p : Lane) (x : Obj) :
    Tail (fun i => member (tower p i) x ↔ p ∈ (row x).1) := by
  apply ((lane_tail p (row x).1).and (avoid p (row x).2.finite_toSet)).mono
  rintro i ⟨a,b⟩
  simp only [Finset.mem_coe] at b
  simp [member,a,b]

theorem extensional {a b : Obj} (e : ∀ x, member x a ↔ member x b) : a = b := by
  have eq : (row a).1 = (row b).1 := by
    ext p
    obtain ⟨i,h,j⟩ := ((member_tail p a).and (member_tail p b)).exists
    exact h.symm.trans ((e _).trans j)
  apply row_inj; refine Prod.ext eq ?_
  ext z
  have t := e z
  rw [member,member,eq] at t; tauto

theorem atom_zero : row (atom 0) = ({[]},∅) := by
  have h := row_pack (s := ∅) (n := 0) rfl (closed 0)
  rw [zero_table] at h
  simpa [build,R5KFairFamilies.pack,moveRow,omegaRow,closed,rename,atom,liftPath] using h

theorem atom_one : row (atom 1) = ({[]},{atom 0}) := by
  have h := row_pack (s := ∅) (n := 0) rfl (closed 1)
  rw [one_table] at h
  simpa [build,R5KFairFamilies.pack,moveRow,largeRow,closed,rename,atom,liftPath] using h

theorem omega_out : atom 0 ∉ W := by
  rintro ⟨i,e⟩
  have t := congrArg row e; rw [atom_zero,row_num] at t
  have e' := (congrArg Prod.fst t : (∅ : Finset Lane) = {[]}); simp at e'

theorem omega_iff (x : Obj) : member x (atom 0) ↔ x ∈ W := by
  simp [member,atom_zero,lanes]; rfl

theorem large_iff (x : Obj) : member x (atom 1) ↔ x = atom 0 ∨ x ∈ W := by
  have e : lanes {[]} = W := by ext; simp [lanes]; rfl
  by_cases h : x = atom 0
  · subst x; simp [member,atom_one,e,omega_out]
  simp [member,atom_one,h,e]

theorem numbers : NumberSet rel (atom 0) := by
  have empty : Index.Zero rel (num 0) := by
    intro x m; obtain ⟨_,h,_⟩ := (num_mem _ _).mp m; omega
  have next (i : ℕ) : Check.Succ rel (num i) (num (i+1)) := by
    intro x
    change member x _ ↔ member x _ ∨ _
    rw [num_mem,num_mem,Nat.exists_lt_succ_right,eq_comm (a := x)]
  have mem (i : ℕ) := (omega_iff _).mpr ⟨i,rfl⟩
  refine ⟨⟨_,mem 0,empty⟩,?_,?_⟩
  · intro x m
    obtain ⟨i,rfl⟩ := (omega_iff _).mp m
    exact ⟨_,mem _,next i⟩
  intro x m
  obtain ⟨i,rfl⟩ := (omega_iff _).mp m
  cases i with
  | zero => exact .inl empty
  | succ i => exact .inr ⟨_,mem _,next i⟩

theorem good : NumberSet rel (atom 0) ∧ Head.Ord rel (atom 1) ∧ ¬Index.Zero rel (atom 1) := by
  refine ⟨numbers,⟨?_,?_⟩,fun t => t _ ((large_iff _).mpr (.inl rfl))⟩
  · intro x h y k
    apply (large_iff _).mpr; right
    rcases (large_iff _).mp h with rfl|⟨i,rfl⟩
    · exact (omega_iff _).mp k
    obtain ⟨j,_,e⟩ := (num_mem _ _).mp k; exact ⟨j,e⟩
  intro x h y k z l
  rcases (large_iff _).mp h with rfl|⟨i,rfl⟩
  · obtain ⟨i,rfl⟩ := (omega_iff _).mp k
    obtain ⟨j,_,e⟩ := (num_mem _ _).mp l; exact (omega_iff _).mpr ⟨j,e⟩
  obtain ⟨j,p,rfl⟩ := (num_mem _ _).mp k
  obtain ⟨a,q,e⟩ := (num_mem _ _).mp l
  exact (num_mem _ _).mpr ⟨a,q.trans p,e⟩

variable {w v : World} {x y : Obj} {f : X → X} {q : ℕ}

theorem num_empty (i : ℕ) : ∀ a, a ∉ (num i).2 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro a m
    have j := List.mem_toFinset.mpr m
    change a ∈ letters _ at j
    simp only [← support,row_num,names,data] at j
    simp only [Finset.biUnion_empty,Finset.empty_union,Finset.mem_biUnion] at j
    obtain ⟨x,r,t⟩ := j
    obtain ⟨k,l,rfl⟩ := (digit x i).mp r
    exact ih k l a (List.mem_toFinset.mp t)

theorem num_avail (w : World) (i : ℕ) : Avail w (num i) := fun a m => (num_empty i a m).elim

theorem num_fixed (f : X → X) (i : ℕ) : shift f (num i) = num i := by
  change rename f _ = _
  exact (rename_same (g := id) (fun a m => (num_empty i a (List.mem_toFinset.mp m)).elim)).trans
    (rename_id _)

theorem data_iff : Avail w y ↔ ∀ x ∈ data (row y), Avail w x := by
  constructor
  · intro h x m i j
    have t : i ∈ names (row y) := Finset.mem_biUnion.mpr ⟨x,m,List.mem_toFinset.mpr j⟩
    rw [support] at t; exact h _ (List.mem_toFinset.mp t)
  intro h i j
  have t : i ∈ letters y := List.mem_toFinset.mpr j
  rw [← support,names,Finset.mem_biUnion] at t
  obtain ⟨x,m,n⟩ := t; exact h x m i (List.mem_toFinset.mp n)

def Active (w : World) (p : Lane) := ∀ x, some x ∈ p → Avail w x

theorem live (a : Avail w y) {p : Lane} (m : p ∈ (row y).1) : Active w p :=
  fun x h => data_iff.mp a x (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p,m,in_params.mpr h⟩))

theorem exception (a : Avail w y) (h : x ∈ (row y).2) : Avail w x :=
  data_iff.mp a _ (Finset.mem_union_right _ h)

theorem wrap_avail {c : Option Obj} : Avail w (wrap c x) ↔ Avail w x ∧ ∀ z, c = some z → Avail w z := by
  rw [data_iff,wrap,row_code,data]; simp only [Finset.biUnion_empty,Finset.empty_union,Finset.mem_insert,Option.mem_toFinset]
  exact ⟨fun h => ⟨h _ (.inl rfl),fun z e => h z (.inr e)⟩, fun h z e => e.elim (fun r => r.symm ▸ h.1) (h.2 z)⟩

theorem tower_avail (p : Lane) (i : ℕ) : Avail w (tower p i) ↔ Active w p := by
  induction p with
  | nil => simp [tower,Active,num_avail]
  | cons c p h => rw [tower,wrap_avail,h]; unfold Active; simp only [List.mem_cons]; grind

theorem lane_avail (a : Avail w y) (h : x ∈ lanes (row y).1) : Avail w x := by
  obtain ⟨p,m,i,rfl⟩ := h; exact (tower_avail _ _).mpr (live a m)

theorem down (a : Avail w y) (m : member x y) : Avail w x := by
  by_cases h : x ∈ lanes (row y).1
  · exact lane_avail a h
  exact exception a (m.mpr h)

theorem transport (k : Keep w v q f) (a : Avail w y) : row (shift f y) = moveRow f (row y) :=
  row_shift (fun _ i _ j => k.mono (whole (a _ (List.mem_toFinset.mp i)))
    (whole (a _ (List.mem_toFinset.mp j))))

theorem wrap_shift {c : Option Obj} (k : Keep w v q f) (a : Avail w (wrap c x)) :
    shift f (wrap c x) = wrap (c.map (shift f)) (shift f x) := by
  apply row_inj; rw [transport k a]
  cases c <;> simp [wrap,moveRow,rename,shift]

theorem tower_shift (p : Lane) (i : ℕ) (k : Keep w v q f) (a : Active w p) :
    shift f (tower p i) = tower (liftPath f p) i := by
  induction p with
  | nil => exact num_fixed _ _
  | cons c p h =>
    rw [tower,wrap_shift k ((tower_avail _ i).mpr a),h (fun x m => a x (List.mem_cons_of_mem _ m))]
    rfl

theorem lanes_map (k : Keep w v q f) (a : Avail w y) :
    lanes (row (shift f y)).1 = shift f '' lanes (row y).1 := by
  rw [transport k a]; ext z
  constructor
  · rintro ⟨p,m,i,rfl⟩
    obtain ⟨b,t,rfl⟩ := Finset.mem_image.mp m
    exact ⟨_,⟨b,t,i,rfl⟩,tower_shift _ _ k (live a t)⟩
  rintro ⟨_,⟨p,m,i,rfl⟩,rfl⟩
  exact ⟨_,Finset.mem_image_of_mem _ m,i,(tower_shift _ _ k (live a m)).symm⟩

theorem stable (k : Keep w v q f) (ax : Avail w x) (ay : Avail w y) :
    member (shift f x) (shift f y) ↔ member x y := by
  rw [member,member,lanes_map k ay,transport k ay]
  refine iff_congr ?_ (not_congr ?_)
  · rw [moveRow,Finset.mem_image]
    exact ⟨fun ⟨z,m,e⟩ => (faithful k (exception ay m) ax e) ▸ m,fun m => ⟨_,m,rfl⟩⟩
  exact ⟨fun ⟨z,m,e⟩ => (faithful k (lane_avail ay m) ax e) ▸ m,fun m => ⟨_,m,rfl⟩⟩

theorem back (k : Keep w v q f) (ay : Avail w y) (m : member x (shift f y)) :
    ∃ u, member u y ∧ shift f u = x := by
  suffices h : ∃ u, Avail w u ∧ shift f u = x by
    obtain ⟨u,a,rfl⟩ := h; exact ⟨_,(stable k a ay).mp m,rfl⟩
  by_cases h : x ∈ lanes (row (shift f y)).1
  · rw [lanes_map k ay] at h
    obtain ⟨u,j,e⟩ := h; exact ⟨_,lane_avail ay j,e⟩
  have t := m.mpr h
  rw [transport k ay,moveRow,Finset.mem_image] at t
  obtain ⟨u,j,e⟩ := t
  exact ⟨_,exception ay j,e⟩

end R5KFairParameters
