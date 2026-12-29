import R5KLiveWrite
set_option autoImplicit false
noncomputable section
namespace R5KLiveKeys
open R5KLowerRestart R5KLowerRestart.Inner R5KVarySeed R5KLowerGap BTBMS
open R5KFullRoute (Ticket)
variable {k c a x y n m : ℕ} {W : Word} {T : Row} {L M : List ℕ}

theorem head_lt (k : ℕ) (len : 0 < W.length) (l : x < y) (c : ℕ) (A B : Row) (U V : Word) :
    Inner.print k (W ++ ((c,x)::A)::U) < Inner.print k (W ++ ((c,y)::B)::V) := by
  have le := prefix_le k (U:=W ++ [(c,y)::B]) (by simp) V
  rw [List.append_assoc,List.singleton_append] at le
  refine lt_of_lt_of_le ?_ le
  clear le
  induction y,l using Nat.le_induction generalizing B with
  | base => exact cheaper k len [] c A B U
  | succ y _ ih => exact (ih []).trans (cheaper k len [] c [] B [])

theorem write_lt (k : ℕ) (len : 0 < W.length) (l : List.Lex (· < ·) L M) (c a : ℕ) (T : Row) :
    Inner.print k (W ++ write c a T L) < Inner.print k (W ++ write c a T M) := by
  induction l generalizing c a T W with
  | nil => rw [write_nil,write_cons,List.append_nil]; exact extend k len _ _
  | rel h => rw [write_cons,write_cons]; exact head_lt k len h _ _ _ _ _
  | cons _ ih =>
    rw [write_cons,write_cons,← List.singleton_append,← List.singleton_append (l:=write _ _ _ _),
      ← List.append_assoc,← List.append_assoc]
    exact ih (by simp) _ _ _

def digits (L : List ℕ) (j : ℕ) := L.map Nat.succ ++ List.replicate j 0

theorem digits_lt (h : List.Lex (· < ·) L M) (i j : ℕ) :
    List.Lex (· < ·) (digits L i) (digits M j) := by
  induction h with
  | nil =>
    cases i with
    | zero => exact .nil
    | succ i => simp only [digits,List.map_nil,List.nil_append,List.replicate_succ,List.map_cons,
        List.cons_append]; exact .rel (Nat.zero_lt_succ _)
  | rel h => exact .rel (Nat.succ_lt_succ h)
  | cons _ ih => exact .cons ih

theorem digits_tail (L : List ℕ) (h : n < m) : List.Lex (· < ·) (digits L n) (digits L m) := by
  apply List.Lex.append_left
  induction n generalizing m with
  | zero => cases m with
    | zero => omega
    | succ i => rw [List.replicate_succ]; exact .nil
  | succ i ih =>
    cases m with
    | zero => omega
    | succ j => rw [List.replicate_succ,List.replicate_succ (n:=j)]; exact .cons (ih (by omega))

theorem descent (j : ℕ) (dec : L.Pairwise (· ≥ ·)) (small : ∀ x ∈ L, x < k) (ge : k ≤ a) :
    Down a (digits L j) := by
  induction L generalizing k a with
  | nil =>
    simp only [digits,List.map_nil,List.nil_append]
    clear small dec ge
    induction j generalizing a with
    | zero => trivial
    | succ j ih => rw [List.replicate_succ]; exact ⟨Nat.zero_le _,ih⟩
  | cons x xs ih =>
    obtain ⟨l,d⟩ := List.pairwise_cons.mp dec
    exact ⟨(small x List.mem_cons_self).trans_le ge,ih d (fun t h => Nat.lt_succ_of_le (l t h)) le_rfl⟩

structure Code (n k : ℕ) where
  band : ℕ
  bound : band < n
  labels : List ℕ
  dec : labels.Pairwise (· ≥ ·)
  small : ∀ x ∈ labels, x < k
  tail : ℕ

namespace Code
variable (p q : Code n k)

def word := ladder k p.band ++ write (p.band+1) (k+4) [] (digits p.labels p.tail)

theorem history : History k p.word :=
  (first k p.band).history (descent _ p.dec p.small (by omega))

theorem above : J p.band ≤ Inner.print k p.word := by
  rw [← ladder_key k]; exact prefix_le k (by simp [ladder]) _

theorem below : Inner.print k p.word < J (p.band+1) := by
  rw [← ladder_key k,ladder_next,word]
  have ok := descent p.tail p.dec p.small (a:=k) le_rfl
  cases e : digits p.labels p.tail with
  | nil => rw [write_nil,List.append_nil]; exact extend k (by simp [ladder]) _ _
  | cons x xs =>
    rw [e] at ok
    have h : x ≤ k := ok.1
    rw [write_cons]; exact head_lt k (by simp [ladder]) (by omega : x < k+4) _ _ _ _ _

theorem cert : Certificate k (Inner.print k p.word) :=
  .history p.history (scopeKey _ _) ((show relKey 0 (price 0 4) ≤ J 0 by decide +kernel).trans
    ((prices.monotone (Nat.zero_le _)).trans p.above))

def ticket : Ticket n k where
  price := ⟨_,k,p.cert⟩
  fits := p.cert
  high := (between p.band).1.trans_le p.above
  low := p.below.trans_le (prices.monotone p.bound)

def Before : Prop := p.band < q.band ∨ (p.band = q.band ∧
  (List.Lex (· < ·) p.labels q.labels ∨ (p.labels = q.labels ∧ p.tail < q.tail)))

theorem lt (h : p.Before q) : p.ticket.price < q.ticket.price := by
  rcases h with h|⟨eq,h⟩
  · exact p.below.trans_le ((prices.monotone h).trans q.above)
  change Inner.print k p.word < Inner.print k q.word
  unfold word
  rw [eq]
  apply write_lt k (by simp [ladder])
  rcases h with h|⟨e,h⟩
  · exact digits_lt h _ _
  rw [e]; exact digits_tail _ h
end Code
#print axioms Code.ticket
#print axioms Code.lt
end R5KLiveKeys
