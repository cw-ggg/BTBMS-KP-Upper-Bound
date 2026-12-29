import R5KLowerGap

/-! Literal relative keys. Only the absolute labels are renamed. -/
set_option autoImplicit false
namespace R5KLowerRestart
open BTBMS BTBMS.Closure R5KLowerGap
abbrev Label := Bool × ℕ

def renameLabel (f : ℕ → ℕ) (x : Label) : Label := if x.1 then x else (false,f x.2)
def rename (f : ℕ → ℕ) := Tree.map (renameLabel f)

theorem twice (f g : ℕ → ℕ) (k : Key) : rename g (rename f k) = rename (g ∘ f) k := by
  unfold rename
  rw [map_map_D7, show renameLabel g ∘ renameLabel f = renameLabel (g ∘ f) by
    funext ⟨b,i⟩; cases b <;> rfl]

theorem unit (k : Key) : rename id k = k := by
  rw [rename,show renameLabel id = id by funext ⟨b,i⟩; cases b <;> rfl,Scan.treeMap_id]

theorem strict {f : ℕ → ℕ} (h : StrictMono f) : StrictMono (rename f) := by
  have m : ∀ a b : ℕ, compare (f a) (f b) = compare a b := by
    intro a b
    simp [Nat.compare_eq_ite_lt, h.lt_iff_lt]
  have eq : ∀ a b, keyLabelCmp (renameLabel f a) (renameLabel f b) = keyLabelCmp a b := by
    rintro ⟨b,i⟩ ⟨c,j⟩
    cases b <;> cases c <;> first | rfl | exact m i j
  intro a b l
  rw [Key.lt_iff_keyCmp] at *
  exact (Tree.cmp_map eq a b).trans l

def Scoped (i : ℕ) (k : Key) := ∀ f g : Label → Label,
  (∀ x : Label, (x.1 = false → x.2 < i) → f x = g x) → Tree.map f k = Tree.map g k

variable {i j : ℕ} {k : Key}

theorem Scoped.mono (h : Scoped i k) (l : i ≤ j) : Scoped j k :=
  fun f g e => h f g fun x hx => e x fun b => (hx b).trans_le l

theorem Scoped.eq (h : Scoped i k) {f g : ℕ → ℕ} (w : ∀ a, a < i → f a = g a) :
    rename f k = rename g k := by
  apply h; rintro ⟨b,a⟩ v
  cases b with
  | true => rfl
  | false => exact congrArg (fun z => (false,z)) (w _ (v rfl))

theorem Scoped.map (h : Scoped i k) {f : ℕ → ℕ} (l : ∀ x, x < i → f x < j) :
    Scoped j (rename f k) := by
  intro u v w
  rw [rename,map_map_D7,map_map_D7]
  apply h; rintro ⟨b,a⟩ z
  apply w; cases b with
  | true => intro e; cases e
  | false => exact fun _ => l _ (z rfl)

theorem closed (H : Forest) : Scoped 0 (relKey 0 H) := by
  intro f g eq
  rw [relKey_eq_map,map_map_D7,map_map_D7,show f ∘ relLabel 0 = g ∘ relLabel 0 by
    funext a; apply eq; simp [relLabel]]

def readLabel (i : ℕ) (x : Label) : ℕ := if x.1 then i+x.2 else x.2
def decode (i : ℕ) (k : Key) : Forest := Tree.map (readLabel i) k

theorem Scoped.read (h : Scoped i k) : relKey i (decode i k) = k := by
  rw [decode,relKey_eq_map,map_map_D7]
  refine Eq.trans (h _ id ?_) (Scan.treeMap_id _)
  rintro ⟨b,a⟩ z
  cases b with
  | true => simp [readLabel,relLabel]
  | false => simp [readLabel,relLabel,z rfl]

theorem printing (i : ℕ) (H : Forest) : decode i (relKey i H) = H := by
  rw [decode,relKey_eq_map,map_map_D7,show readLabel i ∘ relLabel i = id by
    funext a; simp [readLabel,relLabel]; split <;> simp_all,Scan.treeMap_id]

theorem outer_shift {c : ℕ} (l : c ≤ i) (d : ℕ) (k : Key) :
    Tree.map (shiftVal c d) (decode i k) = decode (i+d) (rename (QB.shift c d) k) := by
  simp only [decode,rename,map_map_D7]
  congr 1
  funext ⟨b,a⟩
  cases b with
  | false => rfl
  | true => simp [readLabel,renameLabel,shiftVal,show c ≤ i+a by omega]; omega

theorem closed_J (n : ℕ) : Scoped 0 (J n) := by rw [J,relocate]; exact closed _

theorem fixedPrice (i n : ℕ) : relKey i (price i n) = relKey 0 (price 0 n) := by
  have row (a : ℕ) : Tree.mapCol (relLabel i) (List.replicate a (i+2,Tree.empty)) =
      Tree.mapCol (relLabel 0) (List.replicate a (0+2,Tree.empty)) := by
    induction a with
    | zero => rfl
    | succ a ih => rw [List.replicate_succ,List.replicate_succ,Tree.mapCol,Tree.mapCol,ih]; simp [relLabel,Tree.empty,Tree.map,Tree.mapCols]
  simp only [price,relKey_eq_map,Tree.map,Tree.mapCols,Tree.mapCol,row]
  simp [relLabel,Tree.empty,Tree.map,Tree.mapCols]

end R5KLowerRestart
