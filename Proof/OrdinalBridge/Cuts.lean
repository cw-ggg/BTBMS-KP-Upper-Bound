import IBLP030

/-!
The 03011–0302 interval, using the original operation and the actual
standard order. The first lemma is the key-order analogue of the
rank argument in IBLP.Shift.TR.Corridor. We include the jump from
0301 to the seven-row prefix of 03012, obtained by taking a prefix of its second child.
-/
set_option autoImplicit false
namespace OrdinalBridge
open IBLP IBLP.WF030

variable {X Y A T : Diagram}

theorem toward (p : Path D X) (q : Path D Y) (h : keys Y ≤ keys X) : Path X Y := by
  rcases sound030.comparable p q with a|a
  · exact a
  rcases pathCases a with e|e
  · rw [e]; exact .here _
  exact (h ((sound030.ofPath q).down e).2).elim

theorem preserve (q : Path D T) (d : Path X Y) (a : T <+: X) (h : keys T ≤ keys Y) :
    T <+: Y := by
  rcases barrier d a with b|b
  · exact b
  rcases pathCases b with b|b
  · rw [b]; exact List.prefix_refl _
  exact (h ((sound030.ofPath q).down b).2).elim

/-- Between a prefix of child `k` and its parent, the same prefix persists.
    In particular we do not require a prefix of *every* child. -/
theorem cell (p : Path D X) (q : Path D T) {k : Nat} (a : A <+: op X k)
    (lo : keys A ≤ keys T) (hi : keys T < keys X) : A <+: T := by
  have s := sound030.ofPath p
  have u := p.next k (s.always k)
  have v := u.trans (Path.ofPrefix a)
  rcases unroll (toward p q (List.le_of_lt hi)) with eq|⟨_,j,b⟩
  · rw [eq] at hi; exact (List.lt_irrefl _ hi).elim
  rcases Nat.lt_or_ge j k with h|h
  · exact preserve v ((Path.ofPrefix (s.nested (Nat.le_of_lt h))).trans b) a lo
  exact preserve v b (a.trans (s.nested h)) lo

/-- A prefix has smaller or equal key, even if the resulting word is empty. -/
theorem prefix_le (h : X <+: Y) : keys X ≤ keys Y := by
  by_cases e : X=Y
  · rw [e]; exact List.le_refl _
  exact List.le_of_lt (strictPrefix h e)

def U : Diagram := B ++ [⟨3,[0,1,2,5,6],[]⟩]
def P : Diagram := B ++ [⟨3,[2,3,4,5,6],[]⟩]

/-- Decreasing list of cuts. The endpoints are 0 and 37. -/
def cut : Nat → Diagram
  | 0 => P ++ [⟨3,[2,3,4,5,6,7],[6]⟩]
  | 1 => P ++ [⟨1,[5,6,7],[]⟩]
  | 2 => P ++ [⟨3,[2,3,4,6,7],[]⟩]
  | 3 => P ++ [⟨3,[0,1,2,6,7],[]⟩]
  | 4 => P ++ [⟨1,[6,7],[]⟩]
  | 5 => P ++ [⟨3,[2,3,4,5,7],[]⟩]
  | 6 => P ++ [⟨3,[0,1,2,5,7],[]⟩]
  | 7 => P ++ [⟨1,[5,7],[]⟩]
  | 8 => P ++ [⟨2,[2,3,4,7],[]⟩]
  | 9 => P ++ [⟨3,[0,1,2,4,7],[]⟩]
  | 10 => P ++ [⟨1,[4,7],[]⟩]
  | 11 => P ++ [⟨1,[2,3,7],[]⟩]
  | 12 => P ++ [⟨3,[0,1,2,3,7],[]⟩]
  | 13 => P ++ [⟨1,[3,7],[]⟩]
  | 14 => P ++ [⟨2,[0,1,2,7],[]⟩]
  | 15 => P ++ [⟨1,[2,7],[]⟩]
  | 16 => P ++ [⟨1,[0,1,7],[]⟩]
  | 17 => P ++ [⟨1,[1,7],[]⟩]
  | 18 => P ++ [⟨1,[0,7],[]⟩]
  | 19 => P
  | 20 => U ++ [⟨4,[0,1,2,3,5,6,7],[6]⟩]
  | 21 => U ++ [⟨1,[5,6,7],[]⟩]
  | 22 => U ++ [⟨3,[0,1,2,6,7],[]⟩]
  | 23 => U ++ [⟨1,[6,7],[]⟩]
  | 24 => U ++ [⟨3,[0,1,2,5,7],[]⟩]
  | 25 => U ++ [⟨1,[5,7],[]⟩]
  | 26 => U ++ [⟨2,[2,3,4,7],[]⟩]
  | 27 => U ++ [⟨3,[0,1,2,4,7],[]⟩]
  | 28 => U ++ [⟨1,[4,7],[]⟩]
  | 29 => U ++ [⟨1,[2,3,7],[]⟩]
  | 30 => U ++ [⟨3,[0,1,2,3,7],[]⟩]
  | 31 => U ++ [⟨1,[3,7],[]⟩]
  | 32 => U ++ [⟨2,[0,1,2,7],[]⟩]
  | 33 => U ++ [⟨1,[2,7],[]⟩]
  | 34 => U ++ [⟨1,[0,1,7],[]⟩]
  | 35 => U ++ [⟨1,[1,7],[]⟩]
  | 36 => U ++ [⟨1,[0,7],[]⟩]
  | _ => U

def branch (i : Nat) := if i=19 then 2 else 1

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem addresses : fromLimit 0 [3,0,2] = cut 0 ∧ fromLimit 0 [3,0,1] = P ∧
    fromLimit 0 [3,0,1,1] = U ∧ op D 2 = cut 0 ∧ op P 1 = U := by cbv

def nextCut (i : Nat) : Diagram :=
  if i = 19 then (op (cut i) 2).take 7 else op (cut i) 1

private theorem hop0 : nextCut 0 = cut 1 := by cbv
private theorem hop1 : nextCut 1 = cut 2 := by cbv
private theorem hop2 : nextCut 2 = cut 3 := by cbv
private theorem hop3 : nextCut 3 = cut 4 := by cbv
private theorem hop4 : nextCut 4 = cut 5 := by cbv
private theorem hop5 : nextCut 5 = cut 6 := by cbv
private theorem hop6 : nextCut 6 = cut 7 := by cbv
private theorem hop7 : nextCut 7 = cut 8 := by cbv
private theorem hop8 : nextCut 8 = cut 9 := by cbv
private theorem hop9 : nextCut 9 = cut 10 := by cbv
private theorem hop10 : nextCut 10 = cut 11 := by cbv
private theorem hop11 : nextCut 11 = cut 12 := by cbv
private theorem hop12 : nextCut 12 = cut 13 := by cbv
private theorem hop13 : nextCut 13 = cut 14 := by cbv
private theorem hop14 : nextCut 14 = cut 15 := by cbv
private theorem hop15 : nextCut 15 = cut 16 := by cbv
private theorem hop16 : nextCut 16 = cut 17 := by cbv
private theorem hop17 : nextCut 17 = cut 18 := by cbv
private theorem hop18 : nextCut 18 = cut 19 := by cbv
private theorem hop19 : nextCut 19 = cut 20 := by cbv
private theorem hop20 : nextCut 20 = cut 21 := by cbv
private theorem hop21 : nextCut 21 = cut 22 := by cbv
private theorem hop22 : nextCut 22 = cut 23 := by cbv
private theorem hop23 : nextCut 23 = cut 24 := by cbv
private theorem hop24 : nextCut 24 = cut 25 := by cbv
private theorem hop25 : nextCut 25 = cut 26 := by cbv
private theorem hop26 : nextCut 26 = cut 27 := by cbv
private theorem hop27 : nextCut 27 = cut 28 := by cbv
private theorem hop28 : nextCut 28 = cut 29 := by cbv
private theorem hop29 : nextCut 29 = cut 30 := by cbv
private theorem hop30 : nextCut 30 = cut 31 := by cbv
private theorem hop31 : nextCut 31 = cut 32 := by cbv
private theorem hop32 : nextCut 32 = cut 33 := by cbv
private theorem hop33 : nextCut 33 = cut 34 := by cbv
private theorem hop34 : nextCut 34 = cut 35 := by cbv
private theorem hop35 : nextCut 35 = cut 36 := by cbv
private theorem hop36 : nextCut 36 = cut 37 := by cbv


theorem hop_table (i : Nat) (h : i < 37) : nextCut i = cut (i+1) := by
  have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hop0
  · exact hop1
  · exact hop2
  · exact hop3
  · exact hop4
  · exact hop5
  · exact hop6
  · exact hop7
  · exact hop8
  · exact hop9
  · exact hop10
  · exact hop11
  · exact hop12
  · exact hop13
  · exact hop14
  · exact hop15
  · exact hop16
  · exact hop17
  · exact hop18
  · exact hop19
  · exact hop20
  · exact hop21
  · exact hop22
  · exact hop23
  · exact hop24
  · exact hop25
  · exact hop26
  · exact hop27
  · exact hop28
  · exact hop29
  · exact hop30
  · exact hop31
  · exact hop32
  · exact hop33
  · exact hop34
  · exact hop35
  · exact hop36

theorem lengths : ∀ i : Fin 38, (cut i).length = if i.val = 19 ∨ i.val = 37 then 6 else 7 := by
  decide +kernel

theorem hop {i : Nat} (hi : i < 37) : cut (i+1) <+: op (cut i) (branch i) := by
  have a := hop_table i hi
  change (if i=19 then (op (cut i) 2).take 7 else op (cut i) 1) = cut (i+1) at a
  rw [←a,branch]
  split
  · exact List.take_prefix _ _
  exact List.prefix_refl _

theorem reachable (i : Nat) (hi : i ≤ 37) : Path D (cut i) := by
  induction i with
  | zero => rw [←addresses.2.2.2.1]; exact .single _ _ (sound030.always _)
  | succ i ih =>
    have p := ih (by omega)
    exact (p.next (branch i) ((sound030.ofPath p).always _)).trans (Path.ofPrefix (hop hi))

theorem lower_step (i : Nat) (hi : i < 37) : keys (cut (i+1)) < keys (cut i) := by
  have n : cut i ≠ [] := List.ne_nil_of_length_pos (by
    have l := lengths ⟨i,by omega⟩
    change (cut i).length = _ at l
    split at l <;> omega)
  exact List.lt_of_le_of_lt (prefix_le (hop hi)) ((sound030.ofPath (reachable i (Nat.le_of_lt hi))).smaller n _)

theorem lower {i j : Nat} (h : i < j) (b : j ≤ 37) : keys (cut j) < keys (cut i) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h' : i=j
    · subst i; exact lower_step j b
    exact List.lt_trans (lower_step j b) (ih (by omega) (by omega))

theorem actual (i : Nat) (h : i ≤ 37) : Standard (cut i) ∧ StandardFS (cut i) :=
  fromD (reachable i h)

/-- The points called U, P, Q are 37, 19, 0 respectively. -/
theorem endpoints : cut 37 = U ∧ cut 19 = P ∧ cut 0 = op D 2 :=
  ⟨rfl, rfl, addresses.2.2.2.1.symm⟩

theorem path_exact {i j : Nat} (a : i ≤ 37) (b : j ≤ 37) :
    Path (cut i) (cut j) ↔ i ≤ j := by
  constructor
  · intro p
    rcases Nat.lt_or_ge j i with h|h
    · have r := lower h a
      rcases pathCases p with e|e
      · rw [e] at r; exact (List.lt_irrefl _ r).elim
      exact (List.lt_asymm r ((sound030.ofPath (reachable i a)).down e).2).elim
    exact h
  intro h
  rcases Nat.lt_or_ge i j with u|u
  · exact toward (reachable i a) (reachable j b) (List.le_of_lt (lower u b))
  rw [show i=j by omega]; exact .here _

/-- The lower arc reached by going first to 03012 and deleting four rows. -/
theorem first_left : run op P [2,0,0,0,0] = cut 20 := by cbv

theorem walk (i n : Nat) (b : i+n ≤ 37) (same : i+n ≤ 19 ∨ 19 < i) :
    run op (cut i) (List.replicate n 1) = cut (i+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ']
    unfold run
    rw [List.foldl_append]
    change op (run op (cut i) (List.replicate n 1)) 1 = _
    rw [ih (by omega) (by omega)]
    have q := hop_table (i+n) (by omega)
    rw [nextCut,if_neg (by omega)] at q
    exact q

theorem V (j : Nat) (h : j ≤ 17) :
    run op P ([2,0,0,0,0] ++ List.replicate j 1) = cut (20+j) := by
  unfold run
  rw [List.foldl_append]
  change run op (run op P [2,0,0,0,0]) _ = _
  rw [first_left]; exact walk 20 j (by omega) (by omega)

theorem Z (j : Nat) (h : j ≤ 19) :
    run op (op D 2) (List.replicate j 1) = cut j := by
  rw [←endpoints.2.2]
  simpa using walk 0 j (by omega) (by omega)

/-- The address identified with peak(four) in the comparison. -/
theorem tbms_candidate : run op B (List.replicate 7 1 ++ [2,0,1]) =
    four ++ [⟨1,[0,1,5],[]⟩,⟨1,[5,6],[]⟩] := by cbv

/-- Three explicit rows above U used in the comparison. -/
theorem row12 : cut 32 = U ++ [⟨2,[0,1,2,7],[]⟩] ∧
    cut 33 = U ++ [⟨1,[2,7],[]⟩] ∧ cut 34 = U ++ [⟨1,[0,1,7],[]⟩] := by decide +kernel

#print axioms addresses
#print axioms path_exact
#print axioms V
#print axioms Z
#print axioms tbms_candidate
end OrdinalBridge
