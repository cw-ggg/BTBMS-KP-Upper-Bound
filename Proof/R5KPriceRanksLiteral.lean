import R5KPriceRanksRibbon
set_option autoImplicit false
noncomputable section
namespace R5KPriceRanks.Ribbon
open R5KLowerRestart R5KLowerRestart.Inner R5KVarySeed R5KLiveKeys R5KLowerGap BTBMS
variable {k m n : ℕ} {z : ℕ → ℕ}

def recolor (k m : ℕ) (z : ℕ → ℕ) (a : ℕ) :=
  if a = 0 then 0 else if a ≤ k then z (a-1)+1 else m+(a-k)

/-- Evaluation can identify or reorder labels. -/
theorem literalLetter (h : ∀ a, a < k → z a < m) (v a : ℕ) :
    rename z (letter k v a) = letter m v (recolor k m z a) := by
  by_cases e : a = 0
  · subst a; rfl
  by_cases l : a ≤ k
  · have u := h (a-1) (by omega)
    simp [letter,e,l,recolor,u,rename,Tree.map,Tree.mapCols,Tree.mapCol,
      Tree.empty,renameLabel]
  have gap : m < m+(a-k) := by omega
  have eq : m+(a-k)-m = a-k := by omega
  simp only [letter,recolor,if_neg e,if_neg l,if_neg (by omega : m+(a-k) ≠ 0),
    if_neg gap.not_ge,eq,rename,Tree.map,Tree.mapCols]
  generalize a-k+1 = b
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only [List.replicate_succ,Tree.mapCol]
    congr 2
    rw [(List.cons.inj (Tree.node.inj ih)).1]; rfl

theorem literalRow (h : ∀ a, a < k → z a < m) (v : ℕ) (R : Row) :
    Tree.mapCol (renameLabel z) (R.map fun e => ((true,e.1+1),letter k v e.2)) =
    (paint (recolor k m z) R).map fun e => ((true,e.1+1),letter m v e.2) := by
  induction R with
  | nil => rfl
  | cons e R ih =>
    rw [List.map_cons,Tree.mapCol,ih]
    change (_,rename z (letter k v e.2))::_ = _
    rw [literalLetter h]; rfl

theorem literalWord (h : ∀ a, a < k → z a < m) (W : Word) :
    rename z (Inner.print k W) = Inner.print m (W.map (paint (recolor k m z))) := by
  simp only [Inner.print,rename,Tree.map,Tree.mapCols,← List.map_drop,List.zipIdx_map,List.map_map]
  congr 2
  generalize (W.drop 1).zipIdx 2 = L
  induction L with
  | nil => rfl
  | cons r L ih => rw [List.map_cons,List.map_cons,Tree.mapCols,ih,literalRow h]; rfl


theorem literal (l : ∀ a, a < k → z a < m) (n : ℕ) (L : List ℕ) :
    rename z (Inner.print k (word k n L)) = Inner.print m (word m n (L.map (recolor k m z))) := by
  have e : recolor k m z (k+4) = m+4 := by simp [recolor]
  have base : (ladder k n).map (paint (recolor k m z)) = ladder m n := by
    simp [ladder,paint,List.map_map,Function.comp_def,e]
  have rows (c : ℕ) : paint (recolor k m z) (row c L) = row c (L.map (recolor k m z)) := by
    induction L generalizing c with
    | nil => rfl
    | cons a L ih => rw [row,List.map_cons,row,← ih]; rfl
  rw [literalWord l,word,List.map_append,base,List.map_singleton,word]
  simp only [body,paint,List.map_append,List.map_singleton,List.length_map,e]
  rw [show (row (n+1) L).map _ = _ from rows (n+1)]

variable {S : Type} {K : ℕ} {q : OmegaY.Keys.Key K S} {u v : S → ℕ}

def digitOf (k : ℕ) (u : S → ℕ) : WithTop S → ℕ
  | ⊤ => k+1
  | (x : S) => u x+1

def Bound (q : OmegaY.Keys.Key K S) (u : S → ℕ) (k : ℕ) := ∀ i (x : S), q i = ↑x → u x < k

def limit (q : OmegaY.Keys.Key K S) (u : S → ℕ) := Finset.univ.sup (fun i => digitOf 0 u (q i))

theorem ok (q : OmegaY.Keys.Key K S) (u : S → ℕ) : Bound q u (limit q u) := by
  intro i x e
  have l : digitOf 0 u (q i) ≤ limit q u := Finset.le_sup (f:=fun j => digitOf 0 u (q j)) (Finset.mem_univ i)
  rw [e] at l; exact l

theorem Bound.up (h : Bound q u k) (l : k ≤ m) : Bound q u m := fun i x e => (h i x e).trans_le l

def values (q : OmegaY.Keys.Key K S) (k : ℕ) (u : S → ℕ) := List.ofFn (fun i => digitOf k u (q i))

theorem Bound.small (h : Bound q u k) : ∀ a ∈ values q k u, a < k+4 := by
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  cases e : q i with
  | top => change k+1 < _; omega
  | coe x => change u x+1 < _; have := h i x e; omega

def amount (q : OmegaY.Keys.Key K S) (j k : ℕ) (u : S → ℕ) :=
  Inner.print k (word k (K+2*j) (values q k u))

theorem amount_move (j : ℕ) (h : Bound q u k) (l : ∀ a, a < k → z a < m)
    (e : ∀ i (x : S), q i = ↑x → z (u x) = v x) : rename z (amount q j k u) = amount q j m v := by
  rw [amount,literal l,amount]
  congr 2
  rw [values,values,List.map_ofFn]
  apply congrArg List.ofFn; funext i
  simp only [Function.comp_apply]
  cases a : q i with
  | top => simp [digitOf,recolor]
  | coe x => simp [digitOf,recolor,h i x a,e _ _ a]

theorem amount_same (j : ℕ) (h : Bound q u k) (l : k ≤ m) : amount q j k u = amount q j m u := by
  simpa only [unit] using amount_move (z:=id) (m:=m) (v:=u) j h (fun _ a => a.trans_le l)
    (fun _ _ _ => rfl)

theorem amount_read (j : ℕ) (h : Bound q u k) (w : Bound q v m)
    (e : ∀ i (x : S), q i = ↑x → z (u x) = v x) : rename z (amount q j k u) = amount q j m v := by
  let b := (Finset.range k).sup z + 1
  have l (a) (l : a < k) : z a < m+b :=
    (Nat.lt_succ_of_le (Finset.le_sup (f:=z) (Finset.mem_range.mpr l))).trans_le (Nat.le_add_left ..)
  exact (amount_move j h l e).trans (amount_same _ w (Nat.le_add_right ..)).symm

variable [LinearOrder S]

theorem digit_lt {a b : WithTop S} (l : a < b)
    (early : ∀ x : S, a = ↑x → u x < k)
    (rise : ∀ x y : S, a = ↑x → b = ↑y → x < y → u x < u y) :
    digitOf k u a < digitOf k u b := by
  cases a with
  | top => exact (not_top_lt l).elim
  | coe x =>
    cases b with
    | top => exact Nat.succ_lt_succ (early x rfl)
    | coe y => exact Nat.succ_lt_succ (rise x y rfl rfl (WithTop.coe_lt_coe.mp l))

theorem amount_cert (j : ℕ) (h : Bound q u k) (s : Monotone fun i => q i)
    (rise : ∀ i d (x y : S), q i = ↑x → q d = ↑y → x < y → u x < u y) :
    Certificate k (amount q j k u) := by
  apply cert (by simp [values]) _ h.small
  apply List.pairwise_ofFn.mpr
  intro i d l
  rcases (s l.le).lt_or_eq with b|b
  · exact (digit_lt b (h i) (rise i d)).le
  exact le_of_eq (congrArg (digitOf k u) b)
end R5KPriceRanks.Ribbon
