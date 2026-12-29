import R5KCollapseCrew

/-! Finite stages of the positive graph. Prices are indexed by semantic
positions here, and by actual column numbers after placement. -/
set_option autoImplicit false
namespace R5KCollapse
open BTBMS QB QB.History QB.History.Phys Price

structure Stage where
  width : ℕ
  reg : ℕ → ℕ → Price → Prop
  valid : ∀ {a b q}, reg a b q → a < b ∧ b < width ∧ FitsAt (a+1) q

def Paid (G : Stage) (a b : ℕ) (q : Price) :=
  FitsAt (a+1) q ∧ ∃ p, G.reg a b p ∧ q ≤ p

structure Turn (G H : Stage) where
  c : ℕ
  u : ℕ
  β : Price
  above : mark < β
  control : Paid G c u β
  requests : Line
  legal : ∀ e ∈ requests, Paid G e.1 u e.2 ∧ e.2 < β
  width : H.width = G.width + (u-c)
  source : ∀ {a b q}, H.reg a b q →
    (∃ i k p, G.reg i k p ∧ a = shift c (u-c) i ∧ b = shift c (u-c) k ∧
      q ≤ lift c (u-c) p) ∨
    (∃ p, G.reg a b p ∧ b < u ∧ q ≤ p) ∨
    (∃ p, (a,p) ∈ requests ∧ b = u ∧ q ≤ p)

variable {G H : Stage} {a b c j i n t x u : ℕ} {T U : Tape} {p q : Price}

theorem Paid.bounds (h : Paid G a b q) : a < b ∧ b < G.width := by
  obtain ⟨_,_,e,_⟩ := h
  exact ⟨(G.valid e).1,(G.valid e).2.1⟩

abbrev Site := ℕ ↪o ℕ

def tag (z : Site) := move z z.strictMono

variable {z w : Site}

theorem tag_lt (z : Site) : StrictMono (tag z) := move_strict z.strictMono

theorem tag_fits (f : FitsAt (a+1) p) (l : z a < j) : FitsAt j (tag z p) := by
  intro i hi
  obtain ⟨x,hx,rfl⟩ := rename_visible.mp hi
  exact (z.monotone (Nat.le_of_lt_succ (f x hx))).trans_lt l

theorem tag_top (z : Site) (n : ℕ) : tag z (top n) = top n := by
  apply Price.ext
  simp [tag,Price.top,Price.move,rename,Z,Function.comp_def,moveRow,moveSecond]

theorem tag_same (f : FitsAt (a+1) p) (l : ∀ i, i ≤ a → w i = z i) : tag w p = tag z p := by
  apply Price.ext
  apply List.map_congr_left
  rintro ⟨i,v⟩ h
  cases v with
  | label x =>
    have e := l x (Nat.le_of_lt_succ (f x ⟨_,h,rfl⟩))
    simp [moveRow,moveSecond,e]
  | _ => rfl

structure Board (T : Tape) (G : Stage) (z : Site) (t x : ℕ) : Prop where
  early : ∀ a, a < G.width → z a < t
  path : ∀ {a b q}, G.reg a b q → Link T (tag z q) (z b) (z a)
  all : ∀ {a b}, a < b → b < G.width → Link T mark (z b) (z a)
  weak : ∀ a, a < G.width → Link T help t (z a)
  strong : ∀ a, a < G.width → a ≤ x → Link T mark t (z a)

theorem Board.paid (r : Board T G z t x) (h : Paid G a b q) : Link T (tag z q) (z b) (z a) := by
  obtain ⟨_,_,e,l⟩ := h
  exact (r.path e).weaken ((tag_lt z).monotone l)

theorem Board.left (r : Board T G z t x) (l : Left T U j) (v : t < j) : Board U G z t x :=
  ⟨r.early,fun e => l.link (r.path e) ((r.early _ (G.valid e).2.1).trans v),
    fun e h => l.link (r.all e h) ((r.early _ h).trans v),
    fun a h => l.link (r.weak a h) v,fun a h m => l.link (r.strong a h m) v⟩

namespace Turn
variable (r : Turn G H)

theorem lt : r.c < r.u := r.control.bounds.1
theorem bound : r.u < G.width := r.control.bounds.2

def old := shift r.c (r.u-r.c)

theorem old_lt : StrictMono r.old := fun _ _ => shift_strict _ _ _ _

theorem at_cut : r.old r.c = r.u := by have := r.lt; simp [old,shift]; omega

theorem range {a : ℕ} (h : a < G.width) : r.old a < H.width := by
  rw [r.width]; unfold old shift; split <;> omega

theorem cases_pos {a : ℕ} (h : a < H.width) : a < r.u ∨
    ∃ b, r.c ≤ b ∧ b < G.width ∧ a = r.old b := by
  by_cases t : a < r.u
  · exact .inl t
  rw [r.width] at h
  have := r.lt
  refine .inr ⟨a-(r.u-r.c),by omega,by omega,?_⟩
  unfold old shift; split <;> omega

theorem below (h : a < r.u) : a < G.width := h.trans r.bound

theorem pay (d : Board T G z t x) (lt : t < j) :
    ∃ q, FitsAt j q ∧ q < tag z r.β ∧ mark ≤ q ∧ ∀ e ∈ r.requests, tag z e.2 ≤ q := by
  let A : Line := r.requests.map fun e => (z e.1,tag z e.2)
  have h : ∀ e ∈ A, FitsAt j e.2 ∧ e.2 < tag z r.β := by
    intro e he
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp he
    have a := r.legal w hw
    exact ⟨tag_fits a.1.1 ((d.early _ (r.below a.1.bounds.1)).trans lt),(tag_lt z) a.2⟩
  have l : mark < tag z r.β := by
    have o := (tag_lt z) r.above
    rw [mark,tag_top] at o; exact o
  obtain ⟨q,a,b,c,u⟩ := budget A (fun e he => (h e he).1) (fun e he => (h e he).2)
    (mark_fits j) l
  exact ⟨q,a,b,c,fun e he => u (z e.1,tag z e.2) (List.mem_map.mpr ⟨e,he,rfl⟩)⟩

end Turn
end R5KCollapse
