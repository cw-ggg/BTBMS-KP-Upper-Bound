import R5KFairCompileTrace

/-! Codes of finite modifications of finitely many singleton towers. A support of size n
is numbered in increasing order before choosing any countable bijection. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairFamilies
open R5KFairCompile Function
open R5KLowerRestart.FairRun (X b)

abbrev Word (α : Type) := ℕ × List α
abbrev Row (α : Type) := Finset ℕ × Finset (Word α)
variable {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]

def letters (x : Word α) := x.2.toFinset
def names (r : Row α) := r.2.biUnion letters
def rename (f : α → β) (x : Word α) : Word β := (x.1,x.2.map f)
def moveRow (f : α → β) (r : Row α) : Row β := (r.1,r.2.image (rename f))

theorem letters_rename (f : α → β) (x : Word α) : letters (rename f x) = (letters x).image f := by
  ext; simp [letters,rename]

theorem names_move (f : α → β) (r : Row α) : names (moveRow f r) = (names r).image f := by
  simp only [names,moveRow,Finset.image_biUnion,letters_rename,Finset.biUnion_image]

omit [DecidableEq β] in
theorem rename_same {f g : α → β} {x : Word α} (h : ∀ a ∈ letters x, f a = g a) :
    rename f x = rename g x := by
  exact Prod.ext rfl (List.map_congr_left (fun a m => h a (List.mem_toFinset.mpr m)))

theorem move_same {f g : α → β} {r : Row α} (h : ∀ a ∈ names r, f a = g a) :
    moveRow f r = moveRow g r := by
  refine Prod.ext rfl (Finset.image_congr ?_)
  exact fun x m => rename_same fun a j => h a (Finset.mem_biUnion.mpr ⟨x,m,j⟩)

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] in
theorem rename_comp (f : α → β) (g : β → γ) (x : Word α) :
    rename g (rename f x) = rename (g ∘ f) x := by simp [rename]

omit [DecidableEq α] in
theorem move_compose (f : α → β) (g : β → γ) (r : Row α) :
    moveRow g (moveRow f r) = moveRow (g ∘ f) r := by
  simp [moveRow,Finset.image_image,comp_def,rename_comp]

omit [DecidableEq α] in
theorem rename_id (x : Word α) : rename id x = x := by simp [rename]

theorem move_id (r : Row α) : moveRow id r = r := by
  simp [moveRow,show rename (id : α → α) = id from funext rename_id]

abbrev Words (n : ℕ) := {u : Word ℕ // letters u = Finset.range n}
abbrev Rows (n : ℕ) := {r : Row ℕ // names r = Finset.range n}

def raw (n : ℕ) : Words n ≃ Rows n := by
  let v (i : ℕ) : Words n := ⟨(i,(Finset.range n).sort (· ≤ ·)),Finset.sort_toFinset (Finset.range n) (· ≤ ·)⟩
  have inj : Injective v := fun i j h => congrArg (fun z : Words n => z.val.1) h
  let u (i : ℕ) : Rows n := ⟨(∅,{(v i).val}),by simp [names,(v i).property]⟩
  have inj' : Injective u := by
    intro i j e
    have a : ({(v i).val} : Finset _) = {(v j).val} := congrArg (fun z : Rows n => z.val.2) e
    exact inj (Subtype.ext (Finset.singleton_injective a))
  letI := Infinite.of_injective v inj
  letI := Infinite.of_injective u inj'
  letI := Denumerable.ofEncodableOfInfinite (Words n)
  letI := Denumerable.ofEncodableOfInfinite (Rows n)
  exact (Denumerable.eqv _).trans (Denumerable.eqv _).symm

def closed (i : ℕ) : Words 0 := ⟨(i,[]),rfl⟩
def omegaRow : Rows 0 := ⟨({0},{(closed 3).val}),by simp [names,closed,letters]⟩
def largeRow : Rows 0 := ⟨({0},{(closed 0).val,(closed 3).val}),by simp [names,closed,letters]⟩
def emptyRow : Rows 0 := ⟨(∅,∅),by simp [names]⟩

def setAt (e : Words 0 ≃ Rows 0) (x : Words 0) (y : Rows 0) := e.trans (Equiv.swap (e x) y)

theorem setAt_hit (e : Words 0 ≃ Rows 0) (x : Words 0) (y : Rows 0) : setAt e x y x = y :=
  Equiv.swap_apply_left ..

theorem setAt_keep {e : Words 0 ≃ Rows 0} {x z : Words 0} {y t : Rows 0}
    (h : e z = t) (a : z ≠ x) (d : t ≠ y) : setAt e x y z = t := by
  rw [setAt,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (e.injective.ne a) (h.symm ▸ d : e z ≠ y),h]

def table : ∀ n, Words n ≃ Rows n
  | 0 => setAt (setAt (setAt (raw 0) (closed 0) omegaRow) (closed 1) largeRow) (closed 3) emptyRow
  | n+1 => raw (n+1)

theorem zero_table : table 0 (closed 0) = omegaRow := by
  rw [table]
  apply setAt_keep _ (by decide) (by decide)
  exact setAt_keep (setAt_hit ..) (by decide) (by decide)

theorem one_table : table 0 (closed 1) = largeRow := by
  rw [table]; exact setAt_keep (setAt_hit ..) (by decide) (by decide)

theorem three_table : table 0 (closed 3) = emptyRow := by rw [table]; exact setAt_hit ..

variable {s : Finset X} {n : ℕ}

def up (s : Finset X) (h : s.card = n) (i : ℕ) : X :=
  if t : i < n then s.orderEmbOfFin h ⟨i,t⟩ else b

def idx (s : Finset X) (h : s.card = n) (x : X) : ℕ :=
  if t : x ∈ s then ((s.orderIsoOfFin h).symm ⟨x,t⟩).val else 0

theorem idx_up (h : s.card = n) (i : ℕ) (hi : i ∈ Finset.range n) : idx s h (up s h i) = i := by
  have j := Finset.mem_range.mp hi
  rw [up,dif_pos j,idx,dif_pos (Finset.orderEmbOfFin_mem ..)]
  exact congrArg Fin.val ((s.orderIsoOfFin h).symm_apply_apply ⟨i,j⟩)

theorem up_idx (h : s.card = n) (x : X) (hx : x ∈ s) : up s h (idx s h x) = x := by
  rw [idx,dif_pos hx,up,dif_pos (Fin.isLt _)]
  exact congrArg Subtype.val ((s.orderIsoOfFin h).apply_symm_apply ⟨x,hx⟩)

theorem up_image (h : s.card = n) : (Finset.range n).image (up s h) = s := by
  ext x; rw [Finset.mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    rw [up,dif_pos (Finset.mem_range.mp hi)]; exact Finset.orderEmbOfFin_mem ..
  intro hx
  exact ⟨idx s h x,by rw [idx,dif_pos hx]; exact Finset.mem_range.mpr (Fin.isLt _),up_idx h _ hx⟩

theorem idx_image (h : s.card = n) : s.image (idx s h) = Finset.range n := by
  conv => lhs; arg 2; rw [← up_image h]
  rw [Finset.image_image,Finset.image_congr (f := idx s h ∘ up s h) (g := id) (fun i a => idx_up h i a),Finset.image_id]

abbrev pack (s : Finset X) (h : s.card = n) (u : Words n) := rename (up s h) u.val
abbrev build (s : Finset X) (h : s.card = n) (u : Rows n) := moveRow (up s h) u.val

theorem letters_pack (h : s.card = n) (u : Words n) : letters (pack s h u) = s := by
  rw [pack,letters_rename,u.property,up_image]

theorem names_build (h : s.card = n) (u : Rows n) : names (build s h u) = s := by
  rw [build,names_move,u.property,up_image]

theorem pack_exists {x : Obj} (h : s.card = n) (e : letters x = s) : ∃ u, pack s h u = x := by
  refine ⟨⟨rename (idx s h) x,by rw [letters_rename,e,idx_image]⟩,?_⟩
  rw [pack,rename_comp,rename_same (f := up s h ∘ idx s h) (g := id) (x := x) (fun a m => up_idx h a (e ▸ m)),rename_id]

theorem build_exists {r : Row X} (h : s.card = n) (e : names r = s) : ∃ u, build s h u = r := by
  refine ⟨⟨moveRow (idx s h) r,by rw [names_move,e,idx_image]⟩,?_⟩
  rw [build,move_compose,move_same (f := up s h ∘ idx s h) (g := id) (r := r) (fun a m => up_idx h a (e ▸ m)),move_id]

theorem unpack (h : s.card = n) (u : Words n) : rename (idx s h) (pack s h u) = u.val := by
  rw [pack,rename_comp,rename_same (f := idx s h ∘ up s h) (g := id) (x := u.val) (fun a m => idx_up h a (u.property ▸ m)),rename_id]

theorem unbuild (h : s.card = n) (u : Rows n) : moveRow (idx s h) (build s h u) = u.val := by
  rw [build,move_compose,move_same (f := idx s h ∘ up s h) (g := id) (r := u.val) (fun a m => idx_up h a (u.property ▸ m)),move_id]

def row (x : Obj) : Row X := build (letters x) rfl
  (table _ (pack_exists (s := letters x) (x := x) rfl rfl).choose)

theorem row_pack (h : s.card = n) (u : Words n) : row (pack s h u) = build s h (table n u) := by
  subst n
  generalize e : pack s rfl u = x
  have es : letters x = s := e ▸ letters_pack rfl u
  subst s
  have t := pack_exists (s := letters x) (x := x) rfl rfl
  have a : t.choose = u := Subtype.ext ((unpack (s := letters x) rfl t.choose).symm.trans
    ((congrArg (rename (idx (letters x) rfl)) (t.choose_spec.trans e.symm)).trans (unpack rfl u)))
  exact congrArg (fun z => build (letters x) rfl (table _ z)) a

theorem support (x : Obj) : names (row x) = letters x := names_build rfl _

theorem row_inj : Injective row := by
  intro x y e
  have a : letters x = letters y := by rw [← support,e,support]
  obtain ⟨u,hu⟩ := pack_exists (s := letters y) (x := x) rfl a
  obtain ⟨v,hv⟩ := pack_exists (s := letters y) (x := y) rfl rfl
  have t := (row_pack (s := letters y) rfl u).symm.trans ((congrArg row hu).trans
    (e.trans ((congrArg row hv.symm).trans (row_pack rfl v))))
  have eq : u = v := (table _).injective (Subtype.ext ((unbuild (s := letters y) rfl _).symm.trans
    ((congrArg (moveRow (idx (letters y) rfl)) t).trans (unbuild rfl _))))
  exact hu.symm.trans (eq ▸ hv)

theorem row_surj : Surjective row := by
  intro r
  obtain ⟨v,e⟩ := build_exists (s := names r) (r := r) rfl rfl
  obtain ⟨u,rfl⟩ := (table _).surjective v
  exact ⟨_,(row_pack (s := names r) rfl u).trans e⟩

theorem row_shift {x : Obj} {f : X → X} (m : StrictMonoOn f (↑(letters x) : Set X)) :
    row (shift f x) = moveRow f (row x) := by
  let s := letters x
  obtain ⟨u,hu⟩ := pack_exists (s := s) (x := x) rfl rfl
  have h : (s.image f).card = s.card := Finset.card_image_of_injOn m.injOn
  have same : ∀ i ∈ Finset.range s.card, f (up s rfl i) = up (s.image f) h i := by
    have e := Finset.orderEmbOfFin_unique h (f := f ∘ s.orderEmbOfFin rfl)
      (fun i => Finset.mem_image_of_mem f (s.orderEmbOfFin_mem rfl i))
      (fun i j l => m (s.orderEmbOfFin_mem rfl i) (s.orderEmbOfFin_mem rfl j)
        ((s.orderEmbOfFin rfl).strictMono l))
    intro i a
    have t := Finset.mem_range.mp a
    rw [up,dif_pos t,up,dif_pos t]; exact congrFun e ⟨i,t⟩
  change row (rename f x) = _
  calc
    _ = row (pack (s.image f) h u) := congrArg row ((congrArg (rename f) hu.symm).trans
      ((rename_comp ..).trans (rename_same (fun i j => same i (u.property ▸ j)))))
    _ = build _ h (table _ u) := row_pack h u
    _ = moveRow f (row x) := by
      have z := (congrArg row hu.symm).trans (row_pack rfl u)
      rw [z,build,build,move_compose]
      exact move_same (fun i j => (same i ((table _ u).property ▸ j)).symm)

end R5KFairFamilies
