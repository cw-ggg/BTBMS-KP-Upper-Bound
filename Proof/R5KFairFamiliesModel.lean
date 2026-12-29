import R5KFairFamiliesCode
import R5KLowerGapNames

/-! Finite changes to finite unions of singleton levels. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairFamilies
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

def one (x : Obj) := code (∅,{x})

noncomputable def tower : ℕ → ℕ → Obj
  | 0, i => num (i+1)
  | k+1, i => one (tower k i)

def layer (k : ℕ) := Set.range (tower k)
def lanes (s : Finset ℕ) : Set Obj := {x | ∃ k ∈ s, x ∈ layer k}
def ground : Set Obj := {x | ∃ k, x ∈ layer k}

def member (x y : Obj) := (x ∈ (row y).2 ↔ x ∉ lanes (row y).1)
def body : Body := fun _ _ => member
def rel : Relation Obj := fun _ => member
def col (y : Obj) : Set Obj := {x | member x y}

@[simp] theorem empty_lanes : lanes ∅ = ∅ := by ext; simp [lanes]

theorem num_mem (x : Obj) (i : ℕ) : member x (num i) ↔ ∃ j < i, num j = x := by
  simp [member,row_num,digit]

@[simp] theorem one_mem (x y : Obj) : member y (one x) ↔ y = x := by
  simp [member,one]

theorem one_inj : Injective one := fun x y e => (one_mem y x).mp (e ▸ (one_mem x x).mpr rfl)

theorem tower_ne_zero (k i : ℕ) : tower k i ≠ num 0 := by
  cases k with
  | zero => exact fun e => Nat.succ_ne_zero i (num_inj e)
  | succ k =>
    intro h
    have m := (one_mem (tower k i) _).mpr rfl
    change member _ (tower (k+1) i) at m
    rw [h,num_mem] at m
    obtain ⟨_,l,_⟩ := m; omega

theorem pos_ne_num (k i j : ℕ) : tower (k+1) i ≠ num j := by
  cases j with
  | zero => exact tower_ne_zero _ _
  | succ j =>
    intro h
    have a := (num_mem _ (j+1)).mpr ⟨0,by omega,rfl⟩
    rw [← h,tower,one_mem] at a
    exact tower_ne_zero _ _ a.symm

theorem tower_eq {k i l j : ℕ} : tower k i = tower l j ↔ k = l ∧ i = j := by
  induction k generalizing l with
  | zero => cases l with
    | zero => simp [tower,num_inj.eq_iff]
    | succ l => exact iff_of_false (Ne.symm (pos_ne_num l j (i+1))) (fun h => by cases h.1)
  | succ k ih => cases l with
    | zero => exact iff_of_false (pos_ne_num k i (j+1)) (fun h => by cases h.1)
    | succ l => simp only [tower,one_inj.eq_iff,ih,Nat.succ.injEq]

theorem tower_inj (k : ℕ) : Injective (tower k) := fun _ _ h => (tower_eq.mp h).2

@[simp] theorem lane_iff (k i : ℕ) (s : Finset ℕ) : tower k i ∈ lanes s ↔ k ∈ s := by
  simp [lanes,layer,tower_eq]

theorem tower_ground (k i : ℕ) : tower k i ∈ ground := ⟨k,i,rfl⟩

theorem lanes_sub (s : Finset ℕ) : lanes s ⊆ ground := fun _ ⟨k,_,h⟩ => ⟨k,h⟩

theorem zero_out : num 0 ∉ ground := by
  rintro ⟨_,_,e⟩; exact tower_ne_zero _ _ e

theorem num_zero : num 0 = atom 3 := by
  have h := row_pack (s := ∅) (n := 0) rfl (closed 3)
  rw [three_table] at h
  apply row_inj
  rw [row_num,digits]
  simpa [build,pack,moveRow,emptyRow,closed,rename,atom] using h.symm

theorem atom_zero : row (atom 0) = ({0},{num 0}) := by
  have h := row_pack (s := ∅) (n := 0) rfl (closed 0)
  rw [zero_table] at h
  rw [num_zero]; simpa [build,pack,moveRow,omegaRow,closed,rename,atom] using h

theorem atom_one : row (atom 1) = ({0},{atom 0,num 0}) := by
  have h := row_pack (s := ∅) (n := 0) rfl (closed 1)
  rw [one_table] at h
  rw [num_zero]; simpa [build,pack,moveRow,largeRow,closed,rename,atom] using h

theorem omega_out : atom 0 ∉ W := by
  rintro ⟨i,e⟩
  have t := congrArg row e; rw [atom_zero,row_num] at t
  have e' := (congrArg Prod.fst t : (∅ : Finset ℕ) = {0}); simp at e'

theorem W_iff (x : Obj) : x ∈ W ↔ x = num 0 ∨ x ∈ lanes {0} := by
  constructor
  · rintro ⟨i,rfl⟩; cases i with
    | zero => exact .inl rfl
    | succ n => exact .inr ⟨0,by simp,n,rfl⟩
  rintro (rfl|⟨k,m,i,rfl⟩)
  · exact ⟨_,rfl⟩
  rw [Finset.mem_singleton] at m; subst k; exact ⟨i+1,rfl⟩

theorem omega_iff (x : Obj) : member x (atom 0) ↔ x ∈ W := by
  have h : x = num 0 → x ∉ lanes {0} := by rintro rfl g; exact zero_out (lanes_sub _ g)
  rw [member,atom_zero,W_iff]; simp only [Finset.mem_singleton]; tauto

theorem large_iff (x : Obj) : member x (atom 1) ↔ x = atom 0 ∨ x ∈ W := by
  by_cases e : x = atom 0
  · subst x
    have h : atom 0 ∉ lanes {0} := fun g => omega_out ((W_iff _).mpr (.inr g))
    simp [member,atom_one,h]
  rw [← omega_iff]; simp [member,atom_one,atom_zero,e]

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
    rw [← support,row_num,names,Finset.mem_biUnion] at j
    obtain ⟨x,r,t⟩ := j
    obtain ⟨k,l,rfl⟩ := (digit x i).mp r
    exact ih k l a (List.mem_toFinset.mp t)

theorem num_avail (w : World) (i : ℕ) : Avail w (num i) := fun a m => (num_empty i a m).elim

theorem num_fixed (f : X → X) (i : ℕ) : shift f (num i) = num i := by
  change rename f _ = _
  exact (rename_same (g := id) (fun a m => (num_empty i a (List.mem_toFinset.mp m)).elim)).trans
    (rename_id _)

theorem one_avail (a : Avail w x) : Avail w (one x) := by
  intro j m
  have h : j ∈ letters (one x) := List.mem_toFinset.mpr m
  rw [← support,one,row_code] at h
  simp [names,letters] at h
  exact a j h

theorem tower_empty (k i : ℕ) : ∀ a, a ∉ (tower k i).2 := by
  induction k with
  | zero => exact num_empty _
  | succ k h =>
    intro a m
    have s : a ∈ letters _ := List.mem_toFinset.mpr m
    rw [← support,tower,one,row_code] at s
    simp [names,letters] at s
    exact h a s

theorem tower_avail (w : World) (k i : ℕ) : Avail w (tower k i) := fun a m => (tower_empty k i a m).elim

theorem tower_fixed (f : X → X) (k i : ℕ) : shift f (tower k i) = tower k i :=
  (rename_same (f := f) (g := id) (x := tower k i)
    (fun a m => (tower_empty k i a (List.mem_toFinset.mp m)).elim)).trans (rename_id _)

theorem exception (a : Avail w y) (h : x ∈ (row y).2) : Avail w x := by
  intro j m
  have u : j ∈ names (row y) := Finset.mem_biUnion.mpr ⟨x,h,List.mem_toFinset.mpr m⟩
  rw [support] at u; exact a _ (List.mem_toFinset.mp u)

theorem down (a : Avail w y) (m : member x y) : Avail w x := by
  by_cases h : x ∈ ground
  · obtain ⟨k,i,rfl⟩ := h; exact tower_avail w k i
  exact exception a (m.mpr (fun t => h (lanes_sub _ t)))

theorem transport (k : Keep w v q f) (a : Avail w y) : row (shift f y) = moveRow f (row y) :=
  row_shift (fun _ i _ j => k.mono (whole (a _ (List.mem_toFinset.mp i)))
    (whole (a _ (List.mem_toFinset.mp j))))

theorem stable (k : Keep w v q f) (ax : Avail w x) (ay : Avail w y) :
    member (shift f x) (shift f y) ↔ member x y := by
  have eq (s : Finset ℕ) : shift f x ∈ lanes s ↔ x ∈ lanes s := by
    unfold lanes layer; simp only [Set.mem_ofPred_eq,Set.mem_range]
    refine exists_congr fun n => and_congr Iff.rfl (exists_congr fun i => ?_)
    exact ⟨fun e => faithful k (tower_avail w n i) ax ((tower_fixed f _ _).trans e),
      fun e => (tower_fixed f _ _).symm.trans (congrArg (shift f) e)⟩
  rw [member,member,transport k ay,eq]
  refine iff_congr ?_ Iff.rfl
  rw [moveRow,Finset.mem_image]
  exact ⟨fun ⟨z,m,e⟩ => (faithful k (exception ay m) ax e) ▸ m,fun m => ⟨_,m,rfl⟩⟩

theorem back (k : Keep w v q f) (ay : Avail w y) (m : member x (shift f y)) :
    ∃ u, member u y ∧ shift f u = x := by
  suffices h : ∃ u, Avail w u ∧ shift f u = x by
    obtain ⟨u,a,rfl⟩ := h; exact ⟨_,(stable k a ay).mp m,rfl⟩
  by_cases h : x ∈ ground
  · obtain ⟨n,i,rfl⟩ := h; exact ⟨_,tower_avail w n i,tower_fixed f n i⟩
  have t := m.mpr (fun u => h (lanes_sub _ u))
  rw [transport k ay,moveRow,Finset.mem_image] at t
  obtain ⟨u,j,e⟩ := t
  exact ⟨_,exception ay j,e⟩

theorem extensional {a b : Obj} (e : ∀ x, member x a ↔ member x b) : a = b := by
  have eq : (row a).1 = (row b).1 := by
    ext k
    obtain ⟨_,⟨i,rfl⟩,h⟩ := (Set.infinite_range_of_injective (tower_inj k)).exists_notMem_finset
      ((row a).2 ∪ (row b).2)
    rw [Finset.mem_union,not_or] at h
    simpa [member,h.1,h.2] using e (tower k i)
  apply row_inj; refine Prod.ext eq ?_
  ext z
  have t := e z
  rw [member,member,eq] at t; tauto

end R5KFairFamilies
