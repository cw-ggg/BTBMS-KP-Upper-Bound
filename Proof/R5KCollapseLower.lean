import R5KCollapseCopies

/-! Lower the selected outer head via an actual nonempty address. -/
set_option autoImplicit false
namespace R5KCollapse
open BTBMS QB QB.History QB.History.Phys Price
variable {c j i n : ℕ} {T U : Tape} {A B : Line} {q p : Price} {E F : Forest}

theorem pos_trans (h : NonemptyReach E F) {G : Forest} (k : Reach F G) : NonemptyReach E G := by
  obtain ⟨u,ne,a⟩ := h
  obtain ⟨v,b⟩ := k
  exact ⟨u ++ v,by simp [ne],by rw [follow_append,a]; exact b⟩

theorem trim (le : i ≤ j) (s : IsStd (forest T j)) : Reach (forest T j) (forest T i) := by
  apply reach_atom s
  apply R4Prefix.AtomPrefix.columns
  rw [R4Validity.columns,R4Validity.columns,forest,forest,Tree.cols,Tree.cols]
  have e : tapeCols T i <+: tapeCols T j := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [tape_add]; exact List.prefix_append ..
  exact e.map _

theorem stable_line (g : Good T (j+1)) (l : T j = A ++ (c,p) :: B) :
    Stable (tapeCols T j) (printLine j A) c := by
  have u := g j (Nat.lt_succ_self _)
  rw [l] at u
  have lt := (u.early _ (List.mem_append.mpr (.inr List.mem_cons_self))).1
  change c < j at lt
  have pos : 0 < j := by omega
  refine stable_of_heads (by simpa) ?_ ?_ ?_
  · have e : T 0 = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      exact fun x hx => Nat.not_lt_zero _ (((g 0 (by omega)).early x hx).1)
    rw [tape_get pos,e]; rfl
  · intro i hi
    rw [tape_length] at hi
    rcases (g (i+1) (by omega)).first with z|⟨r,L,h⟩
    · omega
    rw [tape_get hi,h]
    exact ⟨r.word,printLine (i+1) L,rfl⟩
  · rw [tape_length]
    rcases u.first with z|⟨r,L,h⟩
    · omega
    cases A with
    | nil => simp only [List.nil_append,List.cons.injEq,Prod.mk.injEq] at h
             exact .inl ⟨rfl,by omega⟩
    | cons a A =>
      have ha := (List.cons.inj h).1
      rw [ha]
      exact .inr ⟨j-1,r.word,printLine j A,by omega,by rw [show j-1+1 = j by omega]; rfl⟩

theorem lower_line (s : IsStd (forest T (j+1))) (g : Good T (j+1))
    (l : T j = A ++ (c,p) :: B) (h : q < p) (b : FitsAt j q) :
    NonemptyReach (forest T (j+1))
      (.node (tapeCols T j ++ [control (printLine j (A ++ [(c,q)])) c])) := by
  have a : FitsAt j p := ((g _ (Nat.lt_succ_self j)).early (c,p)
    (by rw [l]; simp)).2
  let D := tapeCols T j
  have len : D.length = j := tape_length
  have r : Reach (forest T (j+1)) (inside D (printLine j A) c p.word) := by
    apply reach_atom s
    rw [forest_succ,l,inside,frame,len,R4Validity.enc_snoc,R4Validity.enc_snoc]
    apply R4Prefix.AtomPrefix.heads
    · simp [R4Validity.col_nil,printLine]
    · rw [R4Validity.entries,R4Validity.entries]
      exact ⟨(printLine j B).map R4Validity.cell,by
        simp [printLine,height,Tree.cols,List.append_assoc]⟩
  obtain ⟨m,w⟩ := p.gen
  obtain ⟨n,z⟩ := q.gen
  have a' : FitsAt D.length p := len.symm ▸ a
  have b' : FitsAt D.length q := len.symm ▸ b
  have step := (stable_line g l).lower_spare w z a' b b' (r.std s) ((key_iff b a').mpr (lt_iff.mp h))
  have e := r.then_pos step
  unfold withBare at e
  rw [tape_length] at e
  simpa only [QB.History.Phys.control,printLine,List.map_append,List.map_singleton,
    List.append_assoc,List.singleton_append] using e

end R5KCollapse
