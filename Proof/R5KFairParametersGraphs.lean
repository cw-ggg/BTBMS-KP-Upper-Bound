import R5KFairParametersSets

/-! Closure of the actual columns and bounds on the graphs they contain. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairParameters
open R5KFairCompile Function R5KLogic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic

theorem pair_off {p x y : Obj} (h : Graph.Pair rel p x y) : p ∉ W := by
  obtain ⟨s,d,a,b,c⟩ := h
  rintro ⟨n,rfl⟩
  obtain ⟨_,lt,_⟩ := (num_mem _ _).mp ((c s).mpr (.inl rfl))
  have zero := (c (num 0)).mp ((num_mem _ _).mpr ⟨0,by omega,rfl⟩)
  have non : member x (num 0) := by
    rcases zero with e|e
    · rw [e]; exact (a x).mpr (.inl rfl)
    rw [e]; exact (b x).mpr (.inl rfl)
  obtain ⟨_,t,_⟩ := (num_mem _ _).mp non; omega

def coords (r : Obj) : Set Obj := {x | ∃ y, Graph.Double rel r x y}

theorem coords_fin (r : Obj) : (coords r).Finite := by
  rcases Set.eq_empty_or_nonempty (coords r) with e|⟨x,y,h⟩
  · rw [e]; exact Set.finite_empty
  apply ((Set.finite_singleton y).insert x).subset
  rintro t ⟨u,d⟩; exact (h _).mp ((d _).mpr (.inl rfl))

def moved (s : Set Obj) := {x | ∃ p ∈ s, ∃ y, Graph.Pair rel p x y ∧ x ≠ y}

theorem moved_finite {s : Set Obj} (t : Tame s) : (moved s).Finite := by
  obtain ⟨l,h,_⟩ := t
  let g := ⋃ p ∈ s \ lanes l, {x | ∃ y, Graph.Pair rel p x y}
  have j : g.Finite := by
    apply h.biUnion
    intro p _; apply Set.Subsingleton.finite
    rintro x ⟨_,u⟩ y ⟨_,v⟩; exact (u.injective v).1
  apply (j.union ((l.biUnion params).finite_toSet.biUnion (fun z _ => coords_fin z))).subset
  rintro x ⟨p,m,y,e,ne⟩
  by_cases u : p ∈ lanes l
  · right
    obtain ⟨k,r,i,rfl⟩ := u
    cases k with
    | nil => exact (pair_off e ⟨i,rfl⟩).elim
    | cons c k =>
      obtain ⟨a,b,s,d,h⟩ := e
      rcases (wrap_mem _ _ _).mp ((h a).mpr (.inl rfl)) with ea|ea
      · rcases (wrap_mem _ _ _).mp ((h b).mpr (.inr rfl)) with eb|eb
        · rw [← ea] at eb; subst b
          exact (ne (or_self_iff.mp ((s y).mp ((d y).mpr (.inr rfl)))).symm).elim
        exact Set.mem_biUnion (Finset.mem_biUnion.mpr ⟨_,r,in_params.mpr (List.mem_cons.mpr (.inl eb.symm))⟩) ⟨_,d⟩
      exact Set.mem_biUnion (Finset.mem_biUnion.mpr ⟨_,r,in_params.mpr (List.mem_cons.mpr (.inl ea.symm))⟩) ⟨_,s⟩
  exact .inl (Set.mem_biUnion ⟨m,u⟩ ⟨y,e⟩)

theorem moved_or_eq {x y f : Obj} (h : Graph.Entry rel f x y) : x ∈ moved (col f) ∨ x = y := by
  obtain ⟨p,m,e⟩ := h
  exact or_iff_not_imp_right.mpr fun d => ⟨p,m,y,e,d⟩

theorem no_test (f : Obj) : ¬Graph.Surj rel f (atom 0) (atom 1) := by
  intro h
  let D := insert (atom 0) (moved (col f) ∩ W)
  haveI : Finite D := (((moved_finite (columns f)).inter_of_left W).insert (atom 0)).to_subtype
  have src {x y} (a : Graph.Entry rel f x y) : x ∈ W := by
    obtain ⟨p,m,t⟩ := a
    obtain ⟨i,_,u,r⟩ := h.1.1 _ m
    rw [(t.injective r).1]; exact (omega_iff _).mp u
  have step (y : D) : ∃ x : D, Graph.Entry rel f x.val y.val := by
    obtain ⟨x,a⟩ := (h.2 y).mp ((large_iff _).mpr (y.property.imp id And.right))
    have m : x ∈ D := by
      rcases moved_or_eq a with r|rfl
      · exact .inr ⟨r,src a⟩
      exact y.property
    exact ⟨⟨x,m⟩,a⟩
  choose g e using step
  have inj : Injective g := by
    intro x y eq
    have a := e x; rw [eq] at a
    obtain ⟨_,_,t⟩ := h.1.2 _ ((omega_iff _).mpr (src a))
    exact Subtype.ext ((t _ a).trans (t _ (e y)).symm)
  obtain ⟨y,t⟩ := Finite.surjective_of_injective inj ⟨atom 0,.inl rfl⟩
  have m := src (e y); rw [t] at m; exact omega_out m

theorem no_table {u f : Obj} (n : NumberSet rel u) : ¬R4Logic.table rel u f := by
  intro h
  obtain ⟨x,_,m,inj⟩ := R5KLowerGap.Names.numerals n
  have j : Tame (⋃ z ∈ join f, col z) := by
    obtain ⟨l,u,v⟩ := tame_join f
    let d := u.union v
    have e : join f = col (code (l,d.toFinset)) := by
      ext z; simp only [col,Set.mem_ofPred_eq,member,row_code,Set.Finite.mem_toFinset,Set.mem_union,Set.mem_sdiff]; tauto
    rw [e,show (⋃ z ∈ col (code (l,d.toFinset)), col z) = join (code (l,d.toFinset)) by ext; simp [col,join]]; exact tame_join _
  let r (p) := {x | ∃ y, Graph.Pair rel p x y}
  have b : (⋃ p ∈ moved (col f), r p).Finite := by
    apply (moved_finite (columns f)).biUnion
    intro p _; apply Set.Subsingleton.finite
    rintro x ⟨_,u⟩ y ⟨_,v⟩; exact (u.injective v).1
  apply Set.infinite_range_of_injective (inj.comp Nat.succ_injective)
  apply (b.union (moved_finite j)).subset
  rintro _ ⟨i,rfl⟩
  obtain ⟨y,_,⟨z,k,p,a,d⟩,_⟩ := h.2 _ (m (i+1)) _ (m 0)
  by_cases e : p = y
  · subst y; obtain ⟨s,_,u,_,l⟩ := d
    exact .inr ⟨p,Set.mem_biUnion (show s ∈ join f from ⟨z,k,(l _).mpr (.inl rfl)⟩)
      ((u p).mpr (.inl rfl)),_,a,fun j => Nat.succ_ne_zero i (inj j)⟩
  exact .inl (Set.mem_biUnion (show p ∈ moved (col f) from ⟨_,k,y,d,e⟩) ⟨_,a⟩)

theorem no_root (Q : Declared.Order) (z : Obj) : ¬R4Logic.root rel Q z := by
  rintro ⟨_,_,_,_,_,_,_,_,n,a,_⟩; exact no_table n a

end R5KFairParameters
