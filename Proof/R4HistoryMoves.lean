import Grammar

/-! Positive rows only. The implicit row 0 is QB.root. A restricts new writes. -/
set_option autoImplicit false
namespace QB.History
variable {X : Type}

abbrev Word (X : Type) := List (Row X)

structure Linear (lt : X → X → Prop) : Prop where
  irr : ∀ x, ¬ lt x x
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  tri : ∀ x y, lt x y ∨ x = y ∨ lt y x

variable {lt : X → X → Prop} {A : X → Prop} {P U V W : Word X}
  {r d : Row X} {i j c n : Nat}

abbrev Below (lt : X → X → Prop) := List.Lex (rowLT lt)

def Z (n : Nat) : Word X := (List.range (n+1)).map fun i => ⟨some i, .pos 0⟩

def Fits (j : Nat) (r : Row X) : Prop :=
  match r.first with
  | none => r.second = .star
  | some p => p < j ∧ ∀ q, r.second = .pos q → q ≤ p

def Shaped : Nat → Word X → Prop
  | _, [] => True
  | j, r :: w => Fits j r ∧ Shaped (j+1) w

abbrev Valid := @Shaped X 1

def Allows (lt : X → X → Prop) (q : Second X) (x : X) : Prop :=
  match q with
  | .star => True
  | .label y => lt x y
  | .pos _ => False

/-- `n` counts extra blocks. The first one is mandatory. -/
def cut (P : Word X) (c : Nat) (seam : Row X) (n : Nat) : Word X :=
  blocks (copyAt c (P.length + 1 - c)) seam (P.drop c) 0 (n+1)

def atom (p : Nat) (x : X) : Row X := ⟨some p, .label x⟩

inductive Action (lt : X → X → Prop) (A : X → Prop) (P : Word X) :
    Row X → Word X → Prop where
  | erase (r : Row X) : Action lt A P r []
  | first {c : Nat} {d : Row X} (q) (n : Nat) (hd : (root :: P)[c]? = some d) :
      Action lt A P ⟨some c, q⟩ (cut P c d n)
  | second {c : Nat} {d : Row X} (p n : Nat) (hd : (root :: P)[c]? = some d) :
      Action lt A P ⟨some p, .pos c⟩ (cut P c ⟨some p, d.second⟩ n)
  | write {x q} (p : Nat) (hx : A x) (h : Allows lt q x) :
      Action lt A P ⟨some p, q⟩ [atom p x, atom p x]

inductive Step (lt : X → X → Prop) (A : X → Prop) : Word X → Word X → Prop where
  | act {P : Word X} {r : Row X} {t : Word X} (a : Action lt A P r t) : Step lt A (P ++ [r]) (P ++ t)

inductive Path {α : Type} (E : α → α → Prop) : α → α → Prop where
  | nil {u} : Path E u u
  | cons {u v w} : E u v → Path E v w → Path E u w

abbrev Run (lt : X → X → Prop) (A : X → Prop) := Path (Step lt A)
def Descent (lt : X → X → Prop) (A : X → Prop) (U V : Word X) : Prop :=
  ∃ W, Run lt A U W ∧ Step lt A W V

theorem Path.trans {α : Type} {E : α → α → Prop} {u v w : α}
    (h : Path E u v) (g : Path E v w) : Path E u w := by
  induction h with
  | nil => exact g
  | cons e _ ih => exact .cons e (ih g)

theorem Step.run (h : Step lt A U V) : Run lt A U V := .cons h .nil

theorem Path.last {α : Type} {E : α → α → Prop} {u v : α} (h : Path E u v) :
    u = v ∨ ∃ w, Path E u w ∧ E w v := by
  induction h with
  | nil => exact .inl rfl
  | cons e _ ih =>
    rcases ih with rfl | ⟨w,p,g⟩
    · exact .inr ⟨_,.nil,e⟩
    · exact .inr ⟨w,.cons e p,g⟩

theorem eraseSuffix (P W : Word X) : Run lt A (P ++ W) P := by
  induction W generalizing P with
  | nil => rw [List.append_nil]; exact .nil
  | cons r W ih =>
    rw [show P ++ r :: W = (P ++ [r]) ++ W by simp]
    exact (ih _).trans (Step.run (by simpa using
      (Step.act (.erase r) : Step lt A (P ++ [r]) (P ++ []))))

theorem erasePrefix (h : U <+: V) : Run lt A V U := by
  obtain ⟨w,rfl⟩ := h
  exact eraseSuffix _ _

theorem shaped_append : Shaped i (P ++ U) ↔ Shaped i P ∧ Shaped (i+P.length) U := by
  induction P generalizing i with
  | nil => simp [Shaped]
  | cons a P ih => simp [Shaped, ih, and_assoc, Nat.add_assoc, Nat.add_comm]

theorem valid_last : Valid (P ++ [r]) ↔ Valid P ∧ Fits (P.length+1) r := by
  simp [Valid, shaped_append, Shaped, Nat.add_comm]

theorem valid_Z (n : Nat) : Valid (Z n : Word X) := by
  have all : ∀ m, Valid ((List.range m).map fun i => (⟨some i, .pos 0⟩ : Row X)) := by
    intro m
    induction m with
    | zero => trivial
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, valid_last]
      exact ⟨ih, by simp [Fits]⟩
  exact all _

theorem Shaped.at_index (h : Shaped i P) (e : P[c]? = some d) : Fits (i+c) d := by
  induction P generalizing i c with
  | nil => simp at e
  | cons a P ih =>
    cases c with
    | zero => simp at e; subst a; exact h.1
    | succ c =>
      rw [Nat.add_succ, ← Nat.succ_add]
      exact ih h.2 (by simpa using e)

theorem donor (h : Valid P) (hd : (root :: P)[c]? = some d) : Fits c d := by
  have g : Shaped 0 (root :: P) := ⟨rfl,h⟩
  simpa using g.at_index hd

theorem Fits.early (h : Fits c d) : Early c d.first ∧ ∀ i, d.second = .pos i → i < c := by
  rcases d with ⟨_|p,q⟩
  · simp [Fits] at h
    subst q
    simp [Early]
  · simp [Fits] at h
    exact ⟨by simpa [Early] using h.1, fun i hi => Nat.lt_of_le_of_lt (h.2 i hi) h.1⟩

theorem Fits.later (h : Fits i d) (hij : i ≤ j) : Fits j d := by
  rcases d with ⟨_|p,q⟩
  · exact h
  · exact ⟨Nat.lt_of_lt_of_le h.1 hij, h.2⟩

theorem shift_mono (c t : Nat) (h : i ≤ j) : shift c t i ≤ shift c t j := by
  unfold shift
  split <;> split <;> omega

theorem Fits.copy (h : Fits j r) (c b i : Nat) : Fits (j+i*b) (copyAt c b i r) := by
  rcases r with ⟨_|p,q⟩
  · simp [Fits] at h
    subst q
    rfl
  · change p < j ∧ _ at h
    change shift c (i*b) p < j+i*b ∧ ∀ q', moveSecond id (shift c (i*b)) q = .pos q' → _
    refine ⟨by unfold shift; split <;> omega, ?_⟩
    cases q with
    | pos v =>
      intro q' he
      cases he
      exact shift_mono _ _ (h.2 v rfl)
    | _ => simp [moveSecond]

theorem Shaped.copy (h : Shaped j P) (c b i : Nat) :
    Shaped (j+i*b) (P.map (copyAt c b i)) := by
  induction P generalizing j with
  | nil => trivial
  | cons r P ih =>
    refine ⟨h.1.copy _ _ _, ?_⟩
    rw [Nat.add_right_comm]
    exact ih h.2

theorem cut_shaped (hp : Valid P) (hc : c ≤ P.length) (hr : Fits (P.length+1) r) :
    Shaped (P.length+1) (cut P c r n) := by
  let b := P.length+1-c
  have hv : Shaped (c+1) (P.drop c) := by
    have h : Valid (P.take c ++ P.drop c) := by rw [List.take_append_drop]; exact hp
    simpa [List.length_take, Nat.min_eq_left hc, Nat.add_comm] using (shaped_append.mp h).2
  suffices h : ∀ i n, Shaped (P.length+1+i*b) (blocks (copyAt c b) r (P.drop c) i n) by
    simpa [cut, b] using h 0 (n+1)
  intro i m
  induction m generalizing i with
  | zero => trivial
  | succ m ih =>
    rw [blocks, Shaped, shaped_append, List.length_map, List.length_drop]
    refine ⟨hr.copy _ _ _, ?_, ?_⟩
    · have eq : P.length+1+i*b+1 = c+1+(i+1)*b := by rw [Nat.succ_mul]; unfold b; omega
      rw [eq]; exact hv.copy _ _ _
    · have eq : P.length+1+i*b+1+(P.length-c) = P.length+1+(i+1)*b := by
        rw [Nat.succ_mul]; unfold b; omega
      rw [eq]; exact ih _

theorem Step.valid (e : Step lt A U V) (h : Valid U) : Valid V := by
  cases e with
  | @act P r t a =>
    obtain ⟨hp,hr⟩ := valid_last.mp h
    refine shaped_append.mpr ⟨hp, ?_⟩
    rw [Nat.add_comm 1]
    cases a with
    | erase => trivial
    | @first c d q n hd =>
      have hc : c < P.length+1 := hr.1
      exact cut_shaped hp (by omega) ((donor hp hd).later (by omega))
    | @second c d p n hd =>
      have hpc : c ≤ p := hr.2 _ rfl
      have hpp : p < P.length+1 := hr.1
      refine cut_shaped hp (by omega) ⟨hpp, ?_⟩
      exact fun i hi => Nat.le_trans (Nat.le_of_lt ((donor hp hd).early.2 _ hi)) hpc
    | write =>
      have hh := hr.1
      simp [Shaped, Fits, atom] at *
      omega

theorem run_valid (h : Run lt A U V) (hU : Valid U) : Valid V := by
  induction h with
  | nil => exact hU
  | cons e _ ih => exact ih (e.valid hU)

end QB.History
