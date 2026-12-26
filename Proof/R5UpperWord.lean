import Std

/-! Rank transfer from one lexicographic word order, simultaneously for all
accepted numerical relations. Paths store their newest vertex first. -/
namespace R5UpperWord

abbrev Earlier := List.Lex (fun x y : Nat => x < y)

def spell (w : List Nat) : List Nat := w.flatMap (fun x => [0, x]) ++ [1]

theorem spell_cons (x : Nat) (w : List Nat) : spell (x :: w) = 0 :: x :: spell w := rfl

def code (e : Nat) (w : List Nat) := e :: spell w.reverse

theorem spell_prefix (s t b : List Nat) (h : spell s ++ b = spell t) :
    s = t ∧ b = [] := by
  induction s generalizing t with
  | nil => cases t <;> simp_all [spell]
  | cons a s ih =>
    cases t with
    | nil => simp [spell] at h
    | cons c t =>
      simp only [spell_cons, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := ih t h.2
      exact ⟨by rw [h.1], rfl⟩

theorem code_prefix {e f : Nat} {s t b : List Nat} (h : code e s ++ b = code f t) :
    e = f ∧ s = t ∧ b = [] := by
  obtain ⟨he, hs⟩ := List.cons.inj h
  obtain ⟨hr, hb⟩ := spell_prefix _ _ _ hs
  exact ⟨he, by simpa using congrArg List.reverse hr, hb⟩

theorem spell_extend (s : List Nat) (x : Nat) : Earlier (spell (s ++ [x])) (spell s) := by
  induction s with
  | nil => exact List.Lex.rel (Nat.zero_lt_succ 0)
  | cons a s ih => exact List.Lex.cons (List.Lex.cons ih)

theorem extend (e x : Nat) (w : List Nat) : Earlier (code e (x :: w)) (code e w) := by
  unfold code
  rw [List.reverse_cons]
  exact List.Lex.cons (spell_extend _ _)

theorem sibling {x y : Nat} (h : x < y) (s : List Nat) :
    Earlier (spell (s ++ [x])) (spell (s ++ [y])) := by
  induction s with
  | nil => exact List.Lex.cons (List.Lex.rel h)
  | cons _ _ ih => exact List.Lex.cons (List.Lex.cons ih)

inductive Path {X : Type u} (r : X → X → Prop) : List X → Prop
  | root : Path r []
  | one (x : X) : Path r [x]
  | push {x y : X} {w : List X} (p : Path r (x :: w)) (l : r y x) : Path r (y :: x :: w)

variable (accept : Nat → Prop) (edge : Nat → Nat → Nat → Prop)

def Domain (u : List Nat) : Prop :=
  ∃ e w, accept e ∧ Path (edge e) w ∧ u = code e w

/-- One rank map suffices. Its restriction to a fixed end vertex need not
be constant across all the paths ending at that vertex. -/
theorem transfer {β : Type} {r : β → β → Prop} (wf : WellFounded r)
    (rank : List Nat → β)
    (mono : ∀ u v, Domain accept edge u → Domain accept edge v →
      Earlier u v → r (rank u) (rank v)) (e : Nat) (ok : accept e) :
    WellFounded (edge e) := by
  have dom (w : List Nat) (h : Path (edge e) w) : Domain accept edge (code e w) :=
    ⟨e, w, ok, h, rfl⟩
  have step (b : β) : ∀ x w, Path (edge e) (x :: w) →
      rank (code e (x :: w)) = b → Acc (edge e) x := by
    induction b using wf.induction with
    | h b ih =>
      intro x w p eq
      constructor
      intro y l
      have nxt := Path.push p l
      have lt := mono _ _ (dom _ nxt) (dom _ p) (extend e y (x :: w))
      rw [eq] at lt
      exact ih _ lt y (x :: w) nxt rfl
  exact ⟨fun x => step _ x [] (Path.one x) rfl⟩

#print axioms spell_cons
#print axioms spell_prefix
#print axioms code_prefix
#print axioms spell_extend
#print axioms extend
#print axioms sibling
#print axioms transfer

/-! A recursive equation on the tree of descending paths. Each query to
an earlier vertex is read at the corresponding immediate child. -/
namespace Sim
universe u v
variable {X : Type u} {Y : Type v}

variable {r : X → X → Prop} {F : X → (X → Y → Prop) → Y → Prop}
    {G : List X → Y → Prop}

def TreeSol (r : X → X → Prop) (F : X → (X → Y → Prop) → Y → Prop)
    (G : List X → Y → Prop) :=
  ∀ x w, Path r (x :: w) → ∀ y,
    G (x :: w) y ↔ F x (fun z t => r z x ∧ G (z :: x :: w) t) y

theorem agree (wf : WellFounded r) (h : TreeSol r F G) (x : X) :
    ∀ w v, Path r (x :: w) → Path r (x :: v) → G (x :: w) = G (x :: v) := by
  induction x using wf.induction with
  | h x ih =>
    intro w v hw hv
    have he : (fun z t => r z x ∧ G (z :: x :: w) t) =
        (fun z t => r z x ∧ G (z :: x :: v) t) := by
      funext z t
      apply propext
      apply and_congr_right
      intro l
      rw [ih z l _ _ (Path.push hw l) (Path.push hv l)]
    funext y
    apply propext
    rw [h x w hw y, h x v hv y, he]

theorem read_single (wf : WellFounded r) (h : TreeSol r F G) (x : X) (y : Y) :
    G [x] y ↔ F x (fun z t => r z x ∧ G [z] t) y := by
  have he : (fun z t => r z x ∧ G [z, x] t) = (fun z t => r z x ∧ G [z] t) := by
    funext z t
    apply propext
    apply and_congr_right
    intro l
    rw [agree wf h z _ _ (Path.push (.one x) l) (.one z)]
  exact (h x [] (.one x) y).trans (iff_of_eq (congrArg (fun H => F x H y) he))

#print axioms agree
#print axioms read_single
end Sim
end R5UpperWord
