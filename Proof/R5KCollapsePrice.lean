import R5KPhysAddress

/-! Dynamic prices with their actual generation witnesses. -/
set_option autoImplicit false
namespace R5KCollapse
open BTBMS QB QB.History QB.History.Phys

@[ext] structure Price where
  word : Word ℕ
  gen : ∃ n, Generated NLT n word

namespace Price
variable {p q : Price} {i j : ℕ}

def FitsAt (i : ℕ) (p : Price) := Supported (· < i) p.word

theorem FitsAt.mono (h : FitsAt i p) (l : i ≤ j) : FitsAt j p := fun x e => (h x e).trans_le l

def key (p : Price) : Key := .node ((root :: p.word).map keyCol)

theorem keyOf (h : FitsAt i p) : relKey i (height i p.word) = key p := key_height h

theorem key_injective : Function.Injective key := by
  have inj : Function.Injective keyCol := by
    intro a b e
    apply keyCol_eq.mp
    rw [e]; exact keyCol_eq.mpr rfl
  intro p q h
  exact Price.ext (List.cons.inj (List.map_injective_iff.mpr inj (Tree.node.inj h))).2

noncomputable instance : LinearOrder Price := LinearOrder.lift' key key_injective

theorem lt_iff : p < q ↔ Below NLT p.word q.word := by
  have hp := support_sum p.word
  have hq := support_sum q.word
  change key p < key q ↔ _
  rw [← keyOf hp,← keyOf hq, Key.lt_iff_keyCmp, key_iff hp hq]

def move (f : ℕ → ℕ) (hf : StrictMono f) (p : Price) : Price :=
  ⟨rename f p.word, p.gen.imp fun _ h => h.rename_map (fun _ _ l => hf l)⟩

theorem move_strict {f : ℕ → ℕ} (hf : StrictMono f) : StrictMono (move f hf) :=
  fun _ _ l => lt_iff.mpr (below_rename (fun _ _ h => hf h) (lt_iff.mp l))

theorem move_fits {f : ℕ → ℕ} (hf : StrictMono f) (h : FitsAt i p) : FitsAt (f i) (move f hf p) := by
  intro x hx
  obtain ⟨z,hz,rfl⟩ := rename_visible.mp hx
  exact hf (h z hz)

def lift (c d : ℕ) := move (shift c d) (fun _ _ => shift_strict c d _ _)

theorem lift_mono (c d : ℕ) : Monotone (lift c d) := (move_strict (f := shift c d) (fun _ _ => shift_strict c d _ _)).monotone

theorem lift_fixed (h : FitsAt i p) (d : ℕ) : lift i d p = p :=
  Price.ext (rename_fixed h i d le_rfl)

@[simp] theorem lift_zero (c : ℕ) : lift c 0 p = p := by
  apply Price.ext
  change rename (shift c 0) p.word = p.word
  have eq : shift c 0 = id := by funext i; simp [shift]
  rw [eq,rename,show moveRow (X := ℕ) id id = id from ?_, List.map_id]
  funext ⟨a,b⟩; cases b <;> simp [moveRow,moveSecond]

def top (n : ℕ) : Price := ⟨Z n, n, .nil⟩
def mark : Price := top 0
def help : Price := ⟨[⟨some 0,.star⟩],0, Step.run (.act (P := [])
  (.second (c := 0) (d := root) 0 0 rfl))⟩
def low : Price := ⟨[],0,Step.run (.act (P := []) (.erase ⟨some 0,.pos 0⟩))⟩

theorem top_fits (n i : ℕ) : FitsAt i (top n) := fun x hx => (invisible_Z n x hx).elim
theorem mark_fits (i : ℕ) : FitsAt i mark := top_fits 0 i
theorem help_fits (i : ℕ) : FitsAt i help := by
  rintro x ⟨r,hr,e⟩; simp [help] at hr; subst r; contradiction
theorem low_fits (i : ℕ) : FitsAt i low := by rintro x ⟨_,h,_⟩; cases h

theorem low_help : low < help := lt_iff.mpr .nil
theorem help_mark : help < mark := lt_iff.mpr (.rel (.inr ⟨rfl,trivial⟩))
theorem mark_top (n : ℕ) : mark < top (n+1) := by
  rw [lt_iff]
  change Below NLT [_] (Z (n+1))
  rw [Z,List.range_succ_eq_map,List.map_cons]
  apply List.Lex.cons
  simp only [List.range_succ_eq_map,List.map_cons]
  exact .nil
end Price
end R5KCollapse
