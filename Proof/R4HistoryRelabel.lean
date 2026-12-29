import R4HistoryProjection

/-! Transport whole histories by a strict relabelling. Internal indices stay fixed. -/
set_option autoImplicit false
namespace QB.History
variable {X : Type} {lt : X → X → Prop} {A B : X → Prop}
  {P U V W : Word X} {r d : Row X} {i j c n : Nat} {x : X}
variable {Y : Type} {leY : Y → Y → Prop} {f : X → Y}

def rename (f : X → Y) (w : Word X) := w.map (moveRow f id)

theorem renamed_copy (f : X → Y) (c b i : Nat) (r : Row X) :
    moveRow f id (copyAt c b i r) = copyAt c b i (moveRow f id r) := by
  rcases r with ⟨_|p,q⟩ <;> cases q <;> rfl

theorem renamed_cut (f : X → Y) (P : Word X) (r : Row X) (c n : Nat) :
    rename f (cut P c r n) = cut (rename f P) c (moveRow f id r) n := by
  have aux : ∀ (V : Word X) i m b, rename f (blocks (copyAt c b) r V i m) =
      blocks (copyAt c b) (moveRow f id r) (rename f V) i m := by
    intro V i m b
    induction m generalizing i with
    | zero => rfl
    | succ m ih =>
      simp only [rename, blocks, List.map_cons, List.map_append, List.map_map,
        Function.comp_def, renamed_copy] at *
      rw [ih]
  unfold cut
  simp only [rename,List.length_map,← List.map_drop]
  exact aux _ _ _ _

theorem renamed_donor (f : X → Y) (hd : (root :: P)[c]? = some d) :
    (root :: rename f P)[c]? = some (moveRow f id d) := by
  change ((root :: P).map (moveRow f id))[c]? = _
  rw [List.getElem?_map,hd]; rfl

theorem rename_visible {y : Y} : Visible (rename f U) y ↔ ∃ x, Visible U x ∧ f x = y := by
  constructor
  · rintro ⟨r,h,e⟩
    obtain ⟨⟨p,q⟩,hr,rfl⟩ := List.mem_map.mp h
    cases q with
    | label x => exact ⟨x,⟨_,hr,rfl⟩,Second.label.inj e⟩
    | _ => contradiction
  · rintro ⟨x,⟨⟨p,q⟩,hr,hq⟩,rfl⟩
    cases hq
    exact ⟨_,List.mem_map_of_mem hr,rfl⟩

theorem Step.rename_map (mono : ∀ x y, lt x y → leY (f x) (f y))
    {D : Y → Prop} (m : ∀ x, A x → D (f x)) (e : Step lt A U V) :
    Step leY D (rename f U) (rename f V) := by
  cases e with
  | @act P r t a =>
    rw [show rename f (P ++ [r]) = rename f P ++ [moveRow f id r] by simp [rename],
      show rename f (P ++ t) = rename f P ++ rename f t by simp [rename]]
    apply Step.act
    cases a with
    | erase => exact .erase _
    | first q n hd =>
      rw [renamed_cut]
      exact .first _ n (renamed_donor f hd)
    | second p n hd =>
      rw [renamed_cut]
      exact .second p n (renamed_donor f hd)
    | @write x q p hx h =>
      apply Action.write (q:=moveSecond f id q) p (m x hx)
      cases q with
      | label y => exact mono x y h
      | star => trivial
      | pos => contradiction

theorem run_rename (mono : ∀ x y, lt x y → leY (f x) (f y))
    {D : Y → Prop} (m : ∀ x, A x → D (f x)) (h : Run lt A U V) :
    Run leY D (rename f U) (rename f V) := by
  induction h with
  | nil => exact .nil
  | cons e _ ih => exact .cons (e.rename_map mono m) ih

theorem Generated.rename_map (mono : ∀ x y, lt x y → leY (f x) (f y))
    (h : Generated lt n U) : Generated leY n (rename f U) := by
  have he : rename f (Z n) = Z n := by simp [rename,Z,Function.comp_def,moveRow,moveSecond]
  unfold Generated
  rw [← he]
  exact run_rename mono (fun _ _ => trivial) h

theorem below_rename (mono : ∀ x y, lt x y → leY (f x) (f y)) (h : Below lt U V) :
    Below leY (rename f U) (rename f V) := by
  induction h with
  | nil => exact .nil
  | cons _ ih => exact .cons ih
  | @rel a _ b _ hr =>
    apply List.Lex.rel
    rcases a with ⟨p,q⟩
    rcases b with ⟨p',q'⟩
    simp only [rowLT,moveRow,Option.map_id_fun] at hr ⊢
    rcases hr with h|⟨h,g⟩
    · exact .inl h
    · refine .inr ⟨h,?_⟩
      cases q <;> cases q' <;> simp_all [moveSecond,secondLT]

theorem natLinear : Linear (fun i j : Nat => i < j) :=
  ⟨Nat.lt_irrefl, Nat.lt_trans, fun _ _ => by omega⟩

theorem shift_strict (c t i j : Nat) (h : i < j) : shift c t i < shift c t j := by
  unfold shift; split <;> split <;> omega

theorem rename_fixed {u : Nat} {w : Word Nat} (h : Supported (· < u) w) (c t : Nat)
    (hc : u ≤ c) : rename (shift c t) w = w := by
  unfold rename
  induction w with
  | nil => rfl
  | cons r w ih =>
    have he : moveRow (shift c t) id r = r := by
      rcases r with ⟨p,q⟩
      cases q with
      | label x =>
        have hx := h x ⟨_,List.mem_cons_self,rfl⟩
        simp [moveRow,moveSecond,shift,show ¬c ≤ x by omega]
      | _ => simp [moveRow,moveSecond]
    rw [List.map_cons,he,ih]
    exact fun x ⟨a,ha,e⟩ => h x ⟨a,List.mem_cons_of_mem _ ha,e⟩

#print axioms Generated.rename_map
#print axioms below_rename
end QB.History
