import R4HistoryBound
import R4HistoryRelabel

/-! Apply the old transducer's actual first-difference and support lemmas
to same- or different-index generated supplies. -/
set_option autoImplicit false
namespace QB.History
variable {X : Type} {lt : X → X → Prop} {n m : Nat} {U V : Word X}

theorem Generated.weaken (h : Generated lt n U) (e : n ≤ m) : Generated lt m U := by
  induction e with
  | refl => exact h
  | @step k _ ih =>
    have eq : (Z (k+1) : Word X) = Z k ++ [⟨some (k+1),.pos 0⟩] := by
      unfold Z
      rw [List.range_succ,List.map_append,List.map_singleton]
    unfold Generated
    rw [eq]
    exact (eraseSuffix _ _).trans ih

theorem lower_any (ord : Linear lt) (p : Generated lt n U) (q : Generated lt m V) :
    Below lt V U ↔ Descent lt (Visible V) U V :=
  lower_generated ord (p.weaken (Nat.le_max_left n m)) (q.weaken (Nat.le_max_right n m))

def tokenPrice (s : List (Tok X)) (tail : Word X) := rows initial s ++ tail

theorem token_support (s : List (Tok X)) (tail : Word X) (x : X) :
    Visible (tokenPrice s tail) x ↔ .A x ∈ s ∨ Visible tail x := by
  rw [tokenPrice,visible_append]
  exact or_congr (QB.exact_support x s) Iff.rfl

theorem lower_tokens (ord : Linear lt) (p l r : List (Tok X)) {a b : Tok X}
    (ha : symLT lt a b) (l' r' : Word X)
    (old : Generated lt n (tokenPrice (p ++ b :: r) r'))
    (new : Generated lt m (tokenPrice (p ++ a :: l) l')) :
    Descent lt (fun x => .A x ∈ p ++ a :: l ∨ Visible l' x)
      (tokenPrice (p ++ b :: r) r') (tokenPrice (p ++ a :: l) l') := by
  have h := (lower_any ord old new).mp (first_difference root_good ha p l r l' r')
  obtain ⟨T,g,e⟩ := h
  exact ⟨T,run_mono g (fun x => (token_support _ _ x).mp),
    e.mono (fun x => (token_support _ _ x).mp)⟩

#print axioms lower_any
#print axioms lower_tokens
end QB.History
