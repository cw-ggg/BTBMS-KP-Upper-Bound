import R5KFairAxiomsCode
import R5KLowerGapNames

/-! A column is a finite set, or the symmetric difference of the standard
numerals with a finite set. All columns have actual codes. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairAxioms
open R5KFairCompile Function R5KLogic
open R5KLowerRestart.FairRun (X)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic

def code (r : Row X) : Obj := (row_surj r).choose
@[simp] theorem row_code (r : Row X) : row (code r) = r := (row_surj r).choose_spec

noncomputable def digits : ℕ → Finset Obj
  | 0 => ∅
  | n+1 => insert (code (false,digits n)) (digits n)

/-- The original recursion agrees with the finite fold at every index.
The inverse row code is chosen by classical existence. -/
theorem digits_fold (i : ℕ) : digits i = (fun s : Finset Obj => insert (code (false,s)) s)^[i] ∅ := by
  induction i with
  | zero => rfl
  | succ i ih => rw [digits,ih,Function.iterate_succ_apply']

def num (n : ℕ) := code (false,digits n)
def W : Set Obj := Set.range num

theorem digit (x : Obj) (i : ℕ) : x ∈ digits i ↔ ∃ j < i, num j = x := by
  induction i with
  | zero => simp [digits]
  | succ i ih => rw [digits,Finset.mem_insert,ih,Nat.exists_lt_succ_right,or_comm]; simp [num,eq_comm]

theorem row_num (i : ℕ) : row (num i) = (false,digits i) := row_code _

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

theorem infinite_W : W.Infinite := Set.infinite_range_of_injective num_inj

def member (x y : Obj) := (x ∈ (row y).2 ↔ ¬((row y).1 = true ∧ x ∈ W))
def body : Body := fun _ _ => member
def rel : Relation Obj := fun _ => member
def col (y : Obj) : Set Obj := {x | member x y}

theorem num_mem (x : Obj) (i : ℕ) : member x (num i) ↔ ∃ j < i, num j = x := by
  simp [member,row_num,digit]

theorem atom_zero : row (atom 0) = (true,∅) := by
  have h := row_pack (s := ∅) (n := 0) rfl (closed 0)
  rw [zero_table] at h; exact h

theorem atom_one : row (atom 1) = (true,{atom 0}) := by
  have h := row_pack (s := ∅) (n := 0) rfl (closed 1)
  rw [one_table] at h
  simpa [build,pack,moveRow,largeRow,closed,rename,atom] using h

theorem atom_two : row (atom 2) = (false,{atom 2}) := by
  have h := row_pack (s := ∅) (n := 0) rfl (closed 2)
  rw [two_table] at h
  simpa [build,pack,moveRow,loopRow,closed,rename,atom] using h

theorem omega_iff (x : Obj) : member x (atom 0) ↔ x ∈ W := by simp [member,atom_zero]

theorem large_iff (x : Obj) : member x (atom 1) ↔ x = atom 0 ∨ x ∈ W := by
  have ne : atom 0 ∉ W := by
    rintro ⟨i,e⟩
    have t := congrArg row e; rw [atom_zero,row_num] at t; cases t
  by_cases h : x = atom 0
  · subst x; simp [member,atom_one,ne]
  simp [member,atom_one,h]

theorem loop_iff (x : Obj) : member x (atom 2) ↔ x = atom 2 := by simp [member,atom_two]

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

theorem exception (a : Avail w y) (h : x ∈ (row y).2) : Avail w x := by
  intro j m
  have u : j ∈ names (row y) := Finset.mem_biUnion.mpr ⟨x,h,List.mem_toFinset.mpr m⟩
  rw [support] at u; exact a _ (List.mem_toFinset.mp u)

theorem down (a : Avail w y) (m : member x y) : Avail w x := by
  by_cases h : x ∈ W
  · obtain ⟨i,rfl⟩ := h; exact num_avail w i
  exact exception a (m.mpr (fun t => h t.2))

theorem transport (k : Keep w v q f) (a : Avail w y) : row (shift f y) = moveRow f (row y) :=
  row_shift (fun _ i _ j => k.mono (whole (a _ (List.mem_toFinset.mp i)))
    (whole (a _ (List.mem_toFinset.mp j))))

theorem stable (k : Keep w v q f) (ax : Avail w x) (ay : Avail w y) :
    member (shift f x) (shift f y) ↔ member x y := by
  have eq : shift f x ∈ W ↔ x ∈ W := by
    unfold W; simp only [Set.mem_range]
    exact exists_congr fun i => ⟨fun e => faithful k (num_avail w i) ax ((num_fixed f _).trans e),
      fun e => (num_fixed f _).symm.trans (congrArg (shift f) e)⟩
  rw [member,member,transport k ay,eq]
  refine iff_congr ?_ Iff.rfl
  rw [moveRow,Finset.mem_image]
  exact ⟨fun ⟨z,m,e⟩ => (faithful k (exception ay m) ax e) ▸ m,fun m => ⟨_,m,rfl⟩⟩

theorem back (k : Keep w v q f) (ay : Avail w y) (m : member x (shift f y)) :
    ∃ u, member u y ∧ shift f u = x := by
  suffices h : ∃ u, Avail w u ∧ shift f u = x by
    obtain ⟨u,a,rfl⟩ := h; exact ⟨_,(stable k a ay).mp m,rfl⟩
  by_cases h : x ∈ W
  · obtain ⟨i,rfl⟩ := h; exact ⟨_,num_avail w i,num_fixed f i⟩
  have t := m.mpr (fun u => h u.2)
  rw [transport k ay,moveRow,Finset.mem_image] at t
  obtain ⟨u,j,e⟩ := t
  exact ⟨_,exception ay j,e⟩

theorem extensional {a b : Obj} (e : ∀ x, member x a ↔ member x b) : a = b := by
  obtain ⟨x,m,h⟩ := infinite_W.exists_notMem_finset ((row a).2 ∪ (row b).2)
  rw [Finset.mem_union,not_or] at h
  have eq : (row a).1 = (row b).1 := by
    have t := e x
    simp only [member,h.1,h.2,m,and_true,false_iff,not_not] at t
    exact Bool.eq_iff_iff.mpr t
  apply row_inj; refine Prod.ext eq ?_
  ext z
  have t := e z
  rw [member,member,eq] at t; tauto

end R5KFairAxioms
