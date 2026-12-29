import R5KLiveTicket
set_option autoImplicit false
noncomputable section
namespace R5KLiveKeys
open R5KLowerRestart R5KLowerRestart.Inner R5KVarySeed BTBMS
variable {k m n : ℕ} {z : Site}

def changeLetter (k m : ℕ) (z : Site) (a : ℕ) :=
  if a = 0 then 0 else if a ≤ k then z (a-1)+1 else m+(a-k)

abbrev InRange (k m : ℕ) (z : Site) := ∀ i, i < k → z i < m

theorem change_strict (h : InRange k m z) : StrictMono (changeLetter k m z) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have a := h (i-1)
  have b : i ≠ 0 → z (i-1) < z i := fun _ => z.strictMono (by omega)
  simp only [changeLetter,Nat.add_sub_cancel]
  split_ifs <;> first | contradiction | omega

def paint (f : ℕ → ℕ) (T : Row) : Row := T.map fun e => (e.1,f e.2)

theorem rename_letter (h : InRange k m z) (v a : ℕ) :
    rename z (letter k v a) = letter m v (changeLetter k m z a) := by
  by_cases e : a = 0
  · subst a; rfl
  by_cases l : a ≤ k
  · have u := h (a-1) (by omega)
    simp [letter,e,l,changeLetter,u,rename,Tree.map,Tree.mapCols,Tree.mapCol,
      Tree.empty,renameLabel]
  have gap : m < m+(a-k) := by omega
  have eq : m+(a-k)-m = a-k := by omega
  simp only [letter,changeLetter,if_neg e,if_neg l,if_neg (by omega : m+(a-k) ≠ 0),
    if_neg gap.not_ge,eq,rename,Tree.map,Tree.mapCols]
  generalize a-k+1 = b
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only [List.replicate_succ,Tree.mapCol]
    congr 2
    rw [(List.cons.inj (Tree.node.inj ih)).1]; rfl

theorem rename_row (h : InRange k m z) (v : ℕ) (R : Row) :
    Tree.mapCol (renameLabel z) (R.map fun e => ((true,e.1+1),letter k v e.2)) =
    (paint (changeLetter k m z) R).map fun e => ((true,e.1+1),letter m v e.2) := by
  induction R with
  | nil => rfl
  | cons e R ih =>
    rw [List.map_cons,Tree.mapCol,ih]
    change (_,rename z (letter k v e.2))::_ = _
    rw [rename_letter h]; rfl

theorem rename_print (h : InRange k m z) (W : Word) :
    rename z (Inner.print k W) = Inner.print m (W.map (paint (changeLetter k m z))) := by
  simp only [Inner.print,rename,Tree.map,Tree.mapCols,← List.map_drop,List.zipIdx_map,List.map_map]
  congr 2
  generalize (W.drop 1).zipIdx 2 = L
  induction L with
  | nil => rfl
  | cons r L ih => rw [List.map_cons,List.map_cons,Tree.mapCols,ih,rename_row h]; rfl

theorem paint_write {f : ℕ → ℕ} (h : Function.Injective f) (c a : ℕ) (T : Row) (L : List ℕ) :
    (write c a T L).map (paint f) = write c (f a) (paint f T) (L.map f) := by
  induction L generalizing c a T with
  | nil => rfl
  | cons x xs ih =>
    have e : paint f (rest c a x T) = rest c (f a) (f x) (paint f T) := by
      simp only [rest,h.eq_iff]; split <;> rfl
    rw [write_cons,List.map_cons,List.map_cons,write_cons,ih,e]
    exact congrArg (· :: _) (show paint f ((c,x)::rest c a x T) = _ by
      change (c,f x)::paint f (rest c a x T) = _; rw [e])

namespace Code
variable (p : Code n k)

def map (z : Site) {m : ℕ} (h : InRange k m z) : Code n m where
  band := p.band
  bound := p.bound
  labels := p.labels.map z
  dec := p.dec.map z (fun _ _ a => z.monotone a)
  small := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact h _ (p.small x hx)
  tail := p.tail

theorem map_digits (z : Site) (m : ℕ) : (digits p.labels p.tail).map (changeLetter k m z) =
    digits (p.labels.map z) p.tail := by
  simp only [digits,List.map_append,List.map_map,List.map_replicate]
  refine congrArg (· ++ List.replicate p.tail 0) (List.map_congr_left ?_)
  intro x hx
  simp [changeLetter,show x+1 ≤ k from p.small x hx]

theorem map_word (z : Site) (h : InRange k m z) :
    (p.word.map (paint (changeLetter k m z))) = (p.map z h).word := by
  have e : changeLetter k m z (k+4) = m+4 := by simp [changeLetter]
  rw [word,List.map_append,paint_write (change_strict h).injective,e,p.map_digits]
  have base : (ladder k p.band).map (paint (changeLetter k m z)) = ladder m p.band := by
    simp [ladder,paint,List.map_map,Function.comp_def,e]
  rw [base]; rfl

theorem natural (z : Site) (h : InRange k m z) :
    tag z p.ticket.price = (p.map z h).ticket.price := by
  apply Price.ext
  change rename z (Inner.print k p.word) = Inner.print m (p.map z h).word
  rw [rename_print h,p.map_word z h]
end Code
#print axioms Code.natural
end R5KLiveKeys
