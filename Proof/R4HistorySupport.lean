import R4HistoryMoves

/-! Visible labels suffice, even if the original paths wrote other labels. -/
set_option autoImplicit false
namespace QB.History
variable {X : Type} {lt : X → X → Prop} {A B : X → Prop}
  {P U V W : Word X} {r d : Row X} {i j c n : Nat} {x : X}

def Visible (U : Word X) (x : X) := ∃ r ∈ U, r.second = .label x

def inventory (U : Word X) : List X := U.filterMap fun r =>
  match r.second with
  | .label x => some x
  | _ => none

theorem mem_inventory : x ∈ inventory U ↔ Visible U x := by
  simp only [inventory, List.mem_filterMap, Visible]
  apply exists_congr
  intro a
  cases a.second <;> simp

theorem visible_append : Visible (P ++ U) x ↔ Visible P x ∨ Visible U x := by
  simp [Visible, or_and_right, exists_or]

theorem invisible_Z (n : Nat) (x : X) : ¬ Visible (Z n) x := by
  simp [Z, Visible]

theorem copy_label : (copyAt c n i r).second = .label x ↔ r.second = .label x := by
  cases r with | mk p q => cases q <;> simp [copyAt,moveRow,moveSecond]

theorem blocks_label (h : Visible (blocks (copyAt c n) r V i j) x) :
    r.second = .label x ∨ Visible V x := by
  induction j generalizing i with
  | zero => simp [blocks, Visible] at h
  | succ j ih =>
    obtain ⟨a,ha,hx⟩ := h
    rw [blocks, List.mem_cons, List.mem_append] at ha
    rcases ha with rfl | ha | ha
    · exact .inl (copy_label.mp hx)
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact .inr ⟨b,hb,copy_label.mp hx⟩
    · exact ih ⟨_,ha,hx⟩

theorem cut_label (hd : (root :: P)[c]? = some d) (hr : r.second = d.second)
    (h : Visible (cut P c r n) x) : Visible P x := by
  rcases blocks_label h with he | ⟨a,ha,e⟩
  · have m := List.mem_of_getElem? hd
    rcases List.mem_cons.mp m with rfl | hm
    · rw [hr] at he; contradiction
    · exact ⟨_,hm,hr.symm.trans he⟩
  · exact ⟨a,List.mem_of_mem_drop ha,e⟩

theorem Step.visible (e : Step lt A U V) (h : Visible V x) : Visible U x ∨ A x := by
  cases e with
  | act a =>
    rw [visible_append] at h ⊢
    rcases h with hp | h
    · exact .inl (.inl hp)
    cases a with
    | erase => simp [Visible] at h
    | first _ _ hd => exact .inl (.inl (cut_label hd rfl h))
    | @second c d p n hd => exact .inl (.inl (cut_label (r:=⟨some p, d.second⟩) hd rfl h))
    | @write y q p hy _ =>
      have he : y = x := by simpa [Visible,atom] using h
      exact .inr (he ▸ hy)

theorem run_visible (p : Run lt A U V) (h : Visible V x) : Visible U x ∨ A x := by
  induction p with
  | nil => exact .inl h
  | cons e _ ih => exact (ih h).elim e.visible Or.inr

theorem Step.mono (e : Step lt A U V) (f : ∀ x, A x → B x) : Step lt B U V := by
  cases e with
  | act a =>
    apply Step.act
    cases a with
    | erase => exact .erase _
    | first q n hd => exact .first q n hd
    | second p n hd => exact .second p n hd
    | write p hx hx' => exact .write p (f _ hx) hx'

theorem run_mono (h : Run lt A U V) (f : ∀ x, A x → B x) : Run lt B U V := by
  induction h with
  | nil => exact .nil
  | cons e _ ih => exact .cons (e.mono f) ih

/-- If a forbidden label survives, stop just before its first occurrence.
The old second parent can still write that label or any smaller one. -/
private def Reserve (lt : X → X → Prop) (B : X → Prop) (U W : Word X) :=
  Run lt B U W ∨ ∃ P p x t q, W = P ++ atom p x :: t ∧ ¬ B x ∧ Allows lt q x ∧
    Run lt B U (P ++ [⟨some p,q⟩])

private theorem reserve_write {p : Nat} {q : Second X}
    (h : Run lt B U (P ++ [⟨some p,q⟩])) (hx : Allows lt q x) :
    Reserve lt B U (P ++ [atom p x,atom p x]) := by
  by_cases hb : B x
  · exact .inl (h.trans (Step.act (.write p hb hx)).run)
  · exact .inr ⟨P,p,x,_,q,rfl,hb,hx,h⟩

private theorem reserve_step (ord : Linear lt) (e : Step lt A W V)
    (h : Reserve lt B U W) : Reserve lt B U V := by
  cases e with
  | @act D r t a =>
    rcases h with h | ⟨P,p,x,z,q,eq,hx,hq,g⟩
    · cases a with
      | erase => exact .inl (h.trans (Step.act (.erase _)).run)
      | first q n hd => exact .inl (h.trans (Step.act (.first q n hd)).run)
      | second p n hd => exact .inl (h.trans (Step.act (.second p n hd)).run)
      | write _ _ hw => exact reserve_write h hw
    rcases List.eq_nil_or_concat z with rfl | ⟨z',b,rfl⟩
    · obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp eq
      unfold atom at a
      cases a with
      | erase => exact .inl (g.trans (Step.act (.erase _)).run)
      | first _ n hd => exact .inl (g.trans (Step.act (.first q n hd)).run)
      | write _ _ hy =>
        apply reserve_write g
        cases q with
        | star => trivial
        | pos => contradiction
        | label => exact ord.trans hy hq
    · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at eq
      obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp eq
      exact .inr ⟨P,p,x,z' ++ t,q,by simp,hx,hq,g⟩

/-- Remove every write outside the target support. No assumption on the
source support or on previous visits to a repeated label is needed. -/
theorem normalize (ord : Linear lt) (h : Run lt A U V) (b : ∀ x, Visible V x → B x) :
    Run lt B U V := by
  have advance : ∀ {W T}, Run lt A W T → Reserve lt B U W → Reserve lt B U T := by
    intro W T p
    induction p with
    | nil => exact id
    | cons e _ ih => exact fun g => ih (reserve_step ord e g)
  rcases advance h (.inl .nil) with p | ⟨P,p,x,t,q,rfl,hx,_,_⟩
  · exact p
  · exact False.elim (hx (b x ⟨atom p x,by simp,rfl⟩))

def Generated (lt : X → X → Prop) (n : Nat) (U : Word X) :=
  Run lt (fun _ => True) (Z n) U

theorem exact_support (ord : Linear lt) (h : Generated lt n U) :
    Run lt A (Z n) U ↔ ∀ x, Visible U x → A x := by
  refine ⟨fun xh x hx => ?_, normalize ord h⟩
  exact (run_visible xh hx).resolve_left (invisible_Z _ _)

#print axioms normalize
#print axioms exact_support
end QB.History
