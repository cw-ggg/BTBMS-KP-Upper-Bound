import Std

/-! The row transducer for the one-row double-bare grammar. `n` counts positive
rows already emitted. The stack restores the row and term base before an item.
A forced `T` after `D` does not push twice. A fragment is `Safe` if it never
closes an item that started before that fragment. -/
set_option autoImplicit false
namespace QB
variable {X Y : Type}

inductive Tok (X : Type) where
  | T | W | D | A (x : X) | stop

inductive Second (X : Type) where
  | label (x : X) | star | pos (i : Nat)

structure Row (X : Type) where
  first : Option Nat
  second : Second X

def root : Row X := ⟨none, .star⟩

structure Frame (X : Type) where
  a : Nat
  row : Row X

structure State (X : Type) where
  n : Nat
  a : Nat
  prev : Row X
  stack : List (Frame X)

def top (s : State X) : Frame X := s.stack.headD ⟨0, root⟩

def out (s : State X) : Tok X → Row X
  | .T => ⟨some s.n, .pos s.n⟩
  | .W => ⟨some s.n, .pos s.a⟩
  | .D => ⟨some s.n, .star⟩
  | .A x => ⟨some s.n, .label x⟩
  | .stop => (top s).row

def step (s : State X) (t : Tok X) : State X :=
  let pushed := (⟨s.a, s.prev⟩ : Frame X) :: s.stack
  match t with
  | .T => ⟨s.n+1, s.n, out s t, s.stack⟩
  | .W | .A _ => ⟨s.n+1, s.a, out s t, pushed⟩
  | .D => ⟨s.n+1, s.n+1, root, pushed⟩
  | .stop => ⟨s.n+1, (top s).a, out s t, s.stack.tail⟩

def rows (s : State X) : List (Tok X) → List (Row X)
  | [] => []
  | t :: l => out s t :: rows (step s t) l

def after (s : State X) (l : List (Tok X)) := l.foldl step s

theorem rows_append (s : State X) (u v : List (Tok X)) :
    rows s (u ++ v) = rows s u ++ rows (after s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons t l ih => simp [rows, ih, after]

theorem rows_length (s : State X) (u : List (Tok X)) : (rows s u).length = u.length := by
  induction u generalizing s <;> simp_all [rows]

def Early (n : Nat) (p : Option Nat) := ∀ i, p = some i → i < n

def Good (s : State X) : Prop :=
  Early s.n s.prev.first ∧ ∀ frame ∈ s.stack, Early s.n frame.row.first

theorem top_early {s : State X} (h : Good s) : Early s.n (top s).row.first := by
  cases s with | mk n a r l =>
    cases l with
    | nil => simp [top, root, Early]
    | cons f l => exact h.2 f (by simp)

theorem Early.weaken {n : Nat} {p : Option Nat} (h : Early n p) : Early (n+1) p :=
  fun i e => Nat.lt_succ_of_lt (h i e)

theorem step_good {s : State X} (h : Good s) (t : Tok X) : Good (step s t) := by
  have old : ∀ f ∈ s.stack, Early (s.n+1) f.row.first := fun f e => (h.2 f e).weaken
  have last := h.1.weaken
  have back := (top_early h).weaken
  have tail : ∀ f ∈ s.stack.tail, Early (s.n+1) f.row.first :=
    fun f e => old f (List.mem_of_mem_tail e)
  have curr : Early (s.n+1) (some s.n) := by simp [Early]
  have empty : Early (s.n+1) none := by simp [Early]
  cases t <;> simp [Good, step, out, curr, back, last, root, empty] <;> assumption

theorem after_good {s : State X} (h : Good s) (l : List (Tok X)) : Good (after s l) := by
  induction l generalizing s with
  | nil => exact h
  | cons t l ih => exact ih (step_good h t)

/- `T` and `W` have the same symbol rank. They cannot compete in a parsed position. -/
def symLT (lt : X → X → Prop) : Tok X → Tok X → Prop
  | .stop, .stop => False
  | .stop, _ => True
  | .A x, .A y => lt x y
  | .A _, .D | .A _, .T | .A _, .W | .D, .T | .D, .W => True
  | _, _ => False

def secondLT (lt : X → X → Prop) : Second X → Second X → Prop
  | .label x, .label y => lt x y
  | .label _, .star | .label _, .pos _ | .star, .pos _ => True
  | .pos i, .pos j => i < j
  | _, _ => False

def rowLT (lt : X → X → Prop) (r r' : Row X) :=
  (∃ n, r'.first = some n ∧ Early n r.first) ∨
  (r.first = r'.first ∧ secondLT lt r.second r'.second)

theorem out_lt {s : State X} (h : Good s) {lt : X → X → Prop} {t v : Tok X}
    (e : symLT lt t v) : rowLT lt (out s t) (out s v) := by
  have back := top_early h
  cases t <;> cases v <;> simp_all [symLT, rowLT, out, secondLT]

/-- A common parsed prefix with arbitrary additional marker rows. -/
theorem first_difference {s : State X} (h : Good s) {lt : X → X → Prop} {t v : Tok X}
    (e : symLT lt t v) (p u w : List (Tok X)) (l r : List (Row X)) :
    List.Lex (rowLT lt) (rows s (p ++ t :: u) ++ l) (rows s (p ++ v :: w) ++ r) := by
  induction p generalizing s with
  | nil => exact .rel (out_lt h e)
  | cons b p ih => exact .cons (ih (step_good h b))

/- A lower stack can be installed while copying the open prefix ending in D. -/
def renameTok (f : X → Y) : Tok X → Tok Y
  | .A x => .A (f x)
  | .W => .W
  | .D => .D
  | .T => .T
  | .stop => .stop

def moveSecond (f : X → Y) (g : Nat → Nat) : Second X → Second Y
  | .label x => .label (f x)
  | .star => .star
  | .pos i => .pos (g i)

def moveRow (f : X → Y) (g : Nat → Nat) (r : Row X) : Row Y :=
  ⟨r.first.map g, moveSecond f g r.second⟩

def moveFrame (f : X → Y) (g : Nat → Nat) (b : Frame X) : Frame Y :=
  ⟨g b.a, moveRow f g b.row⟩

def move (f : X → Y) (g : Nat → Nat) (z : List (Frame Y)) (s : State X) : State Y :=
  ⟨g s.n, g s.a, moveRow f g s.prev, s.stack.map (moveFrame f g) ++ z⟩

def Allowed (s : State X) (t : Tok X) := t = .stop → s.stack ≠ []

def Safe (s : State X) : List (Tok X) → Prop
  | [] => True
  | t :: l => Allowed s t ∧ Safe (step s t) l

theorem move_step (f : X → Y) (g : Nat → Nat) (z : List (Frame Y)) (s : State X)
    (t : Tok X) (h : Allowed s t) (hg : g (s.n+1) = g s.n + 1) :
    out (move f g z s) (renameTok f t) = moveRow f g (out s t) ∧
    step (move f g z s) (renameTok f t) = move f g z (step s t) := by
  cases s with | mk n a r l =>
    cases l <;> cases t <;>
      simp_all [move, step, renameTok, out, moveRow, moveFrame, moveSecond, root, top, Allowed]

theorem move_rows (f : X → Y) (g : Nat → Nat) (z : List (Frame Y)) (s : State X)
    (l : List (Tok X)) (h : Safe s l) (hg : ∀ i, s.n ≤ i → g (i+1) = g i + 1) :
    rows (move f g z s) (l.map (renameTok f)) = (rows s l).map (moveRow f g) ∧
    after (move f g z s) (l.map (renameTok f)) = move f g z (after s l) := by
  induction l generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons t l ih =>
    obtain ⟨ha,hb⟩ := move_step f g z s t h.1 (hg s.n (Nat.le_refl _))
    have hn : (step s t).n = s.n+1 := by cases t <;> rfl
    obtain ⟨hr,hs⟩ := ih (step s t) h.2 (fun i hi => hg i (by omega))
    simp only [List.map_cons, rows, ha, hb, hr, after, List.foldl_cons]
    exact ⟨True.intro,hs⟩


/-- Erased syntax for an arbitrary forest of complete items. It is intentionally
broader than the weakly descending, typed forests used to encode BH words. -/
inductive Forest : List (Tok X) → Prop where
  | nil : Forest []
  | atom (x : X) : Forest [.A x, .stop]
  | word {l} : Forest l → Forest (.W :: (l ++ [.stop]))
  | compound {l} : Forest l → Forest (.D :: .T :: (l ++ [.stop]))
  | cat {l r} : Forest l → Forest r → Forest (l ++ r)

def advance (s : State X) (d : Nat) : State X := {s with n := s.n + d}

theorem safe_append (s : State X) (l r : List (Tok X)) :
    Safe s (l ++ r) ↔ Safe s l ∧ Safe (after s l) r := by
  induction l generalizing s with
  | nil => simp [Safe, after]
  | cons t l ih => simp [Safe, ih, after, and_assoc]

theorem after_append (s : State X) (l r : List (Tok X)) :
    after s (l ++ r) = after (after s l) r := by simp [after]

theorem restore {l : List (Tok X)} (h : Forest l) (s : State X) :
    Safe s l ∧ after s l = advance s l.length := by
  induction h generalizing s with
  | nil => exact ⟨True.intro, rfl⟩
  | atom x => simp [Safe, Allowed, step, after, advance, top, out]
  | word h ih =>
    obtain ⟨a,b⟩ := ih (step s .W)
    simp only [Safe, safe_append, List.length_cons, List.length_append,
      show ∀ s : State X, ∀ t l, after s (t :: l) = after (step s t) l from
        fun _ _ _ => rfl, after_append, a, b]
    simp [Allowed, step, after, advance, top, out, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm]
  | compound h ih =>
    obtain ⟨a,b⟩ := ih (step (step s .D) .T)
    simp only [Safe, safe_append, List.length_cons, List.length_append,
      show ∀ s : State X, ∀ t l, after s (t :: l) = after (step s t) l from
        fun _ _ _ => rfl, after_append, a, b]
    simp [Allowed, step, after, advance, top, out, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] <;> omega
  | cat hl hr ihl ihr =>
    obtain ⟨a,b⟩ := ihl s
    obtain ⟨c,d⟩ := ihr (after s _)
    rw [safe_append, after_append, d, b, List.length_append]
    rw [b] at c
    exact ⟨⟨a,c⟩, by simp [advance, Nat.add_assoc]⟩

def shift (c d i : Nat) := if c ≤ i then i+d else i

theorem shift_succ {c i : Nat} (d : Nat) (h : c ≤ i) :
    shift c d (i+1) = shift c d i + 1 := by
  simp [shift, h, Nat.le_succ_of_le h, Nat.add_right_comm]

theorem rename_id (l : List (Tok X)) : l.map (renameTok id) = l := by
  have eq : (renameTok id : Tok X → Tok X) = id := by funext t; cases t <;> rfl
  simp [eq]

def atTerm (a : Nat) (stack : List (Frame X)) : State X := ⟨a, a, root, stack⟩

/-- Any initial part of a term up to (but excluding) its own final stop can
be read above a fresh stack. No condition on how many internal stops occur. -/
theorem term_copy {w p z : List (Tok X)} (h : Forest w) (hp : .T :: w = p ++ z)
    (a d : Nat) (stack : List (Frame X)) :
    rows (atTerm (a+d) stack) p = (rows (atTerm a []) p).map (moveRow id (shift a d)) := by
  have safe : Safe (atTerm a []) (.T :: w) :=
    ⟨by simp [Allowed], (restore h _).1⟩
  rw [hp, safe_append] at safe
  have e := (move_rows id (shift a d) stack _ p safe.1 (fun _ hi => shift_succ d hi)).1
  rw [rename_id] at e
  simpa [move, atTerm, shift, moveRow, root, moveSecond] using e

/-- A whole item starts just after c, in an enclosing term with base a < c.
Its copy preserves the two exterior fields, including the row restored at the end. -/
theorem item_copy {v : List (Tok X)} (h : Forest v) {a c : Nat} (ha : a < c)
    (d : Nat) (prev : Row X) (hp : moveRow id (shift c d) prev = prev)
    (stack : List (Frame X)) :
    rows ⟨c+d,a,prev,stack⟩ v = (rows ⟨c,a,prev,[]⟩ v).map (moveRow id (shift c d)) := by
  have e := (move_rows id (shift c d) stack ⟨c,a,prev,[]⟩ v
    (restore h _).1 (fun _ hi => shift_succ d hi)).1
  have gc : shift c d c = c+d := by simp [shift]
  have ga : shift c d a = a := by simp [shift, Nat.not_le_of_gt ha]
  rw [rename_id] at e
  simpa [move, hp, gc, ga] using e

theorem fixed_open {c b a : Nat} (d : Nat) (hb : b < c) (ha : a < c) :
    moveRow (id : X → X) (shift c d) ⟨some b, .pos a⟩ = ⟨some b, .pos a⟩ := by
  simp [moveRow, moveSecond, shift, Nat.not_le_of_gt hb, Nat.not_le_of_gt ha]

/-- The outermost stop has an actual frame for the dummy row. -/
def initial : State X := atTerm 0 [⟨0, root⟩]

theorem root_good : Good (initial : State X) := by
  simp [Good, initial, atTerm, Early, root]

theorem full_safe {w : List (Tok X)} (h : Forest w) :
    Safe initial (.T :: (w ++ [.stop])) := by
  refine ⟨by simp [Allowed], ?_⟩
  rw [safe_append, (restore h _).2]
  exact ⟨(restore h _).1, by simp [Safe, Allowed, advance, step, initial, atTerm]⟩

theorem relabel {w : List (Tok X)} (h : Forest w) (f : X → Y) :
    let t := Tok.T :: (w ++ [.stop])
    rows initial (t.map (renameTok f)) = (rows initial t).map (moveRow f id) := by
  exact (move_rows f id [] _ _ (full_safe h) (fun _ _ => rfl)).1

def Free (x : X) (s : State X) :=
  s.prev.second ≠ .label x ∧ ∀ b ∈ s.stack, b.row.second ≠ .label x

theorem free_step {x : X} {s : State X} (h : Free x s) {t : Tok X} (ht : t ≠ .A x) :
    (out s t).second ≠ .label x ∧ Free x (step s t) := by
  have old := h.2
  have last := h.1
  have tail : ∀ b ∈ s.stack.tail, b.row.second ≠ .label x :=
    fun b hb => old b (List.mem_of_mem_tail hb)
  have back : (top s).row.second ≠ .label x := by
    unfold top
    cases he : s.stack with
    | nil => simp [root]
    | cons b _ => exact old b (by simp [he])
  cases t <;> simp [out, Free, step, root, last, back] at ht ⊢ <;> grind

theorem avoid {x : X} {s : State X} (h : Free x s) (t : List (Tok X)) (ht : .A x ∉ t) :
    ∀ r ∈ rows s t, r.second ≠ .label x := by
  induction t generalizing s with
  | nil => simp [rows]
  | cons b l ih =>
    simp only [List.mem_cons, not_or] at ht
    obtain ⟨a,c⟩ := free_step h (Ne.symm ht.1)
    simp only [rows, List.forall_mem_cons]
    exact ⟨a, ih c ht.2⟩

theorem visible (s : State X) (x : X) (t : List (Tok X)) (ht : .A x ∈ t) :
    ∃ r ∈ rows s t, r.second = .label x := by
  induction t generalizing s with
  | nil => simp at ht
  | cons b l ih =>
    rcases List.mem_cons.mp ht with rfl | h
    · exact ⟨_,List.mem_cons_self, rfl⟩
    obtain ⟨r,hr,he⟩ := ih (step s b) h
    exact ⟨r,List.mem_cons_of_mem _ hr,he⟩

theorem exact_support (x : X) (t : List (Tok X)) :
    (∃ r ∈ rows initial t, r.second = .label x) ↔ .A x ∈ t := by
  refine ⟨?_,visible initial x t⟩
  rintro ⟨r,hr,e⟩
  apply Classical.byContradiction
  exact fun hn => avoid (s:=initial) (by simp [Free, initial, atTerm, root]) t hn r hr e

/-- An in-range first difference against p ++ u ++ z is the same difference
against the infinite periodic supply. It may occur arbitrarily many copies in. -/
theorem periodic {u p z : List X} {r : Nat} (hp : 0 < p.length) (hr : r < u.length)
    (he : ∀ i < r, u[i]? = (p ++ (u ++ z))[i]?) :
    (∀ i < r, u[i]? = p[i % p.length]?) ∧
      (p ++ (u ++ z))[r]? = p[r % p.length]? := by
  have eqn : ∀ i ≤ r, (p ++ (u ++ z))[i]? = p[i % p.length]? := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      by_cases hl : i < p.length
      · rw [List.getElem?_append_left hl, Nat.mod_eq_of_lt hl]
      have hge : p.length ≤ i := by omega
      have hk : i - p.length < r := by omega
      rw [List.getElem?_append_right hge, List.getElem?_append_left (Nat.lt_trans hk hr),
        he _ hk, ih _ (by omega) (by omega), ← Nat.mod_eq_sub_mod hge]
  exact ⟨fun i hi => (he i hi).trans (eqn i (by omega)), eqn r (by omega)⟩


/- Exact unrolling of the output of Action 2. `v` is the segment strictly
between the donor and control. `r` is the new seam. The last fragment lacks
the next seam, which is why N blocks promise only N-1 complete copies. -/
def blocks (f : Nat → X → X) (r : X) (v : List X) (i : Nat) : Nat → List X
  | 0 => []
  | n+1 => f i r :: (v.map (f (i+1)) ++ blocks f r v (i+1) n)

def times (p : List X) : Nat → List X
  | 0 => []
  | n+1 => p ++ times p n

theorem unroll (f : Nat → Row X → Row X) (r : Row X) (v : List (Row X))
    (p : List (Tok X)) (phase : Nat → State X → Prop)
    (cycle : ∀ i s, phase i s → rows s p = (v ++ [r]).map (f i) ∧
      phase (i+1) (after s p))
    (i n : Nat) (s : State X) (h : phase (i+1) s) :
    blocks f r v i (n+1) =
      f i r :: (rows s (times p n) ++ v.map (f (i+n+1))) := by
  induction n generalizing i s with
  | zero => simp [times, blocks, rows]
  | succ n ih =>
    obtain ⟨e,h'⟩ := cycle _ _ h
    rw [blocks,ih (i+1) _ h', times, rows_append, e]
    simp [List.append_assoc, Nat.add_comm, Nat.add_left_comm]

def copyAt (c width i : Nat) : Row X → Row X := moveRow id (shift c (i*width))

theorem copyAt_zero (c width : Nat) (r : Row X) : copyAt c width 0 r = r := by
  have he : shift c 0 = id := by funext i; simp [shift]
  cases r with | mk p q => cases q <;> simp [copyAt, he, moveRow, moveSecond]

theorem after_index (s : State X) (l : List (Tok X)) :
    (after s l).n = s.n + l.length := by
  induction l generalizing s with
  | nil => rfl
  | cons t l ih =>
    change (after (step s t) l).n = _
    rw [ih]
    cases t <;> simp [step, Nat.add_assoc, Nat.add_comm]

/-- One whole item is emitted at each full cycle of an item-closing cut. -/
theorem item_supply {p : List (Tok X)} (h : Forest p) {a c : Nat} (ha : a < c)
    (r : Row X) (hr : ∀ d, moveRow id (shift c d) r = r)
    (v : List (Row X)) (he : rows ⟨c,a,r,[]⟩ p = v ++ [r])
    (z : List (Frame X)) (n : Nat) :
    blocks (copyAt c p.length) r v 0 (n+1) =
    r :: (rows ⟨c+p.length,a,r,z⟩ (times p n) ++ v.map (copyAt c p.length (n+1))) := by
  let phase := fun (i : Nat) (s : State X) => s = ⟨c+i*p.length,a,r,z⟩
  have cycle : ∀ i s, phase i s →
      rows s p = (v ++ [r]).map (copyAt c p.length i) ∧ phase (i+1) (after s p) := by
    intro i s hs
    unfold phase at hs
    subst s
    constructor
    · rw [item_copy h ha _ r (hr _) z, he]; rfl
    · rw [(restore h _).2]
      simp [phase, advance, Nat.add_mul, Nat.add_assoc]
  have u := unroll _ _ _ p phase cycle 0 n ⟨c+p.length,a,r,z⟩ (by simp [phase])
  simpa [copyAt_zero] using u

theorem after_D {p q : List (Tok X)} (e : p = q ++ [.D]) (s : State X) :
    ∃ z, after s p = atTerm (s.n+p.length) z := by
  rw [e, after_append]
  refine ⟨⟨(after s q).a,(after s q).prev⟩ :: (after s q).stack, ?_⟩
  change step (after s q) .D = _
  simp [atTerm,step,after_index,Nat.add_assoc]

/-- At each seam of a D-cut, the next copy reads above a new, potentially
longer stack. The base used by the first T is the previous D position. -/
theorem term_supply {w p q z : List (Tok X)} (h : Forest w) (hp : .T :: w = p ++ z)
    (hend : p = q ++ [.D]) (a : Nat) (r : Row X) (v : List (Row X))
    (he : rows (atTerm a []) p = v ++ [r]) (stack : List (Frame X)) (n : Nat) :
    blocks (copyAt a p.length) r v 0 (n+1) =
    r :: (rows (atTerm (a+p.length) stack) (times p n) ++
      v.map (copyAt a p.length (n+1))) := by
  let phase := fun (i : Nat) (s : State X) => ∃ l, s = atTerm (a+i*p.length) l
  have cycle : ∀ i s, phase i s →
      rows s p = (v ++ [r]).map (copyAt a p.length i) ∧ phase (i+1) (after s p) := by
    intro i s hs
    obtain ⟨l,rfl⟩ := hs
    constructor
    · rw [term_copy h hp _ _ l, he]; rfl
    · obtain ⟨ls,e⟩ := after_D hend (atTerm (a+i*p.length) l)
      exact ⟨ls,by simpa [atTerm, Nat.add_mul, Nat.add_assoc] using e⟩
  have u := unroll _ _ _ p phase cycle 0 n (atTerm (a+p.length) stack)
    ⟨stack,by simp⟩
  simpa [copyAt_zero] using u

#print axioms first_difference
#print axioms restore
#print axioms term_copy
#print axioms item_copy
#print axioms relabel
#print axioms exact_support
#print axioms periodic
#print axioms item_supply
#print axioms term_supply
end QB
