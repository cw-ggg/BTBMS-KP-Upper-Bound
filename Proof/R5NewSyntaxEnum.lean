import R5NewSyntaxJoin
import R5NewChart
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5600
namespace R5NewSyntax
open GapStudy.ThreeSort GapStudy.Refutation R5NewStation
namespace FO
set_option linter.unusedSimpArgs false
variable {M : Model} {D : Table} (C : Chart M D)

def walkLow : ℕ → ℕ → Low
  | 0, _ => .eq 0 0
  | m+1, n =>
    let s := n.unpair.2
    let a := s.unpair.1
    let b := s.unpair.2
    match n.unpair.1 with
    | 0 => .eq a b
    | 1 => .rel a b.unpair.1 b.unpair.2
    | 2 => .mem a b
    | 3 => .elem a b
    | 4 => .neg (walkLow m s)
    | 5 => .and (walkLow m a) (walkLow m b)
    | 6 => .all .num (walkLow m s)
    | 7 => .all .real (walkLow m s)
    | _ => .eq 0 0

theorem walkLow_ok (p : Low) (m : ℕ) (e : sizeOf p ≤ m) : walkLow m (lowCode p) = p := by
  induction p generalizing m <;> cases m <;> try cases ‹Kind›
  all_goals simp at e
  all_goals simp only [walkLow,lowCode,Nat.unpair_pair]
  all_goals congr 1 <;> apply_assumption <;> omega

def enumLow (i : ℕ) := walkLow i.unpair.1 i.unpair.2

theorem enumLow_onto (p : Low) : ∃ i, enumLow i = p := by
  exact ⟨Nat.pair (sizeOf p) (lowCode p),by simp only [enumLow,Nat.unpair_pair,walkLow_ok p _ le_rfl]⟩

def walkGate : ℕ → ℕ → Gate
  | 0, _ => .eq 0 0
  | m+1, n =>
    let s := n.unpair.2
    let a := s.unpair.1
    let b := s.unpair.2
    match n.unpair.1 with
    | 0 => .eq a b
    | 1 => .rel a b.unpair.1 b.unpair.2
    | 2 => .mem a b
    | 3 => .elem a b
    | 4 => .nand (walkGate m a) (walkGate m b)
    | 5 => .bar .num (walkGate m s)
    | 6 => .bar .real (walkGate m s)
    | _ => .eq 0 0

theorem walkGate_ok (p : Gate) (m : ℕ) (e : sizeOf p ≤ m) : walkGate m (gateCode p) = p := by
  induction p generalizing m <;> cases m <;> try cases ‹Kind›
  all_goals simp at e
  all_goals simp only [walkGate,gateCode,Nat.unpair_pair]
  all_goals congr 1 <;> apply_assumption <;> omega

def enumGate (i : ℕ) := walkGate i.unpair.1 i.unpair.2

theorem enumGate_onto (p : Gate) : ∃ i, enumGate i = p := by
  exact ⟨Nat.pair (sizeOf p) (gateCode p),by simp only [enumGate,Nat.unpair_pair,walkGate_ok p _ le_rfl]⟩
variable (q : Arithmetic.Primitive.Presented)

def pick (codes : ℕ × ℕ) (i j k p l n : ℕ) := both (choose (frames i) n)
  (choose (laws codes i j k (enumGate p) (enumLow l)) n)

def row (codes : ℕ × ℕ) (n : ℕ) :=
  let a := n.unpair
  let b := a.2.unpair
  let c := b.2.unpair
  let e := c.2.unpair
  let f := e.2.unpair
  pick codes a.1 b.1 c.1 e.1 f.1 f.2

theorem rows (d : M.U) (h : ∀ n, complete d (row (indices q) n)) (i j k p l n : ℕ) :
    complete d (pick (indices q) i j k p l n) := by
  simpa only [row,Nat.unpair_pair] using
    h (Nat.pair i (Nat.pair j (Nat.pair k (Nat.pair p (Nat.pair l n)))))

theorem rows_ok (h : D.Base q) (n : ℕ) : complete C.d (row (indices q) n) := by
  have ok (i j k p l m : ℕ) : complete C.d (pick (indices q) i j k p l m) :=
    ⟨choose_ok C.d (frames_ok C i) m,
      choose_ok C.d (valid_of_base C q h i j k (enumGate p) (enumLow l)) m⟩
  unfold row
  exact ok _ _ _ _ _ _

theorem from_rows (d : M.U) (h : ∀ n, complete d (row (indices q) n)) :
    ∃ D : Table, ∃ C : Chart M D, C.d = d ∧ D.Base q := by
  have f : Frame d := frame_of d fun i => choose_back d fun n => (rows q d h i 0 0 0 0 n).1
  refine ⟨f.table,f.chart,rfl,base_of_valid f.chart q ?_⟩
  intro i j k p l
  obtain ⟨u,rfl⟩ := enumGate_onto p
  obtain ⟨v,rfl⟩ := enumLow_onto l
  exact choose_back d fun n => (rows q d h i j k u v n).2
end FO

open FO
variable (q : Arithmetic.Primitive.Presented)

def theoryAt (codes : ℕ × ℕ) : Theory := fun i => both (row codes i) (rule_start i) 0

def theory : Theory := theoryAt (indices q)

theorem decodeModel (M : Model) (x : M.U) (h : ∀ i, (theory q i).holds M x []) :
    ∃ D : Table, ∃ C : Chart M D, C.d = x ∧ D.Base q ∧ ∀ i, D.start i := by
  obtain ⟨D,C,rfl,b⟩ := from_rows q x fun i => (h i).1
  exact ⟨D,C,rfl,b,fun i => (spec_start C i).mp (h i).2⟩
end R5NewSyntax
