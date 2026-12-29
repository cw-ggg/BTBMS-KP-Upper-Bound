import R5KPriceRanksRange
set_option autoImplicit false
noncomputable section
namespace R5KPriceRanks.Ribbon
open R5KLowerRestart R5KLowerRestart.Inner R5KVarySeed R5KLiveKeys R5KLowerGap
variable {k c n b : ℕ} {L M : List ℕ}

noncomputable def row (c : ℕ) : List ℕ → Row
  | [] => []
  | a::L => (c,a)::row (c-1) L

theorem snoc (c : ℕ) (L : List ℕ) (b : ℕ) :
    row c (L ++ [b]) = row c L ++ [(c-L.length,b)] := by
  induction L generalizing c with
  | nil => simp [row]
  | cons a L ih => simp [row,ih,Nat.sub_sub,Nat.add_comm]

theorem digit {x : ℕ × ℕ} (h : x ∈ row c L) : x.2 ∈ L := by
  induction L generalizing c with
  | nil => simp [row] at h
  | cons a L ih =>
    rw [row] at h
    rcases List.mem_cons.mp h with rfl|h
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (ih h)

def body (k n : ℕ) (L : List ℕ) := row (n+1) L ++ [(n+1-L.length,k+4)]
def word (k n : ℕ) (L : List ℕ) := ladder k n ++ [body k n L]

set_option maxHeartbeats 500000 in
theorem history (len : L.length ≤ n) (ord : L.Pairwise (· ≤ ·)) (small : ∀ x ∈ L, x < k+4) :
    History k (word k n L) := by
  induction L using List.reverseRecOn with
  | nil => simpa [word,body,row,ladder_next] using ladder_history k (n+1)
  | append_singleton L b ih =>
    obtain ⟨a,_,t⟩ := List.pairwise_append.mp ord
    have lo : b < k+4 := small _ (by simp)
    have old := ih (by simp at len; omega) a (fun _ h => small _ (List.mem_append_left _ h))
    let W := ladder k n
    let P := row (n+1) L
    let c := n+1-L.length
    let Q := P ++ [(c,b)]
    have pos : 0 < c := by simp at len; unfold c; omega
    have bc : c < W.length := by simp [W,ladder,c]
    have ok : ∀ x ∈ P, x.2 ≤ b := fun x m => t _ (digit m) b List.mem_cons_self
    have cut := History.cut (W:=W) (P:=P) (c:=c) (a:=k+4) (B:=[]) (b:=b) (n:=1)
      old bc lo ok (by decide)
    have donor : W.getD c [] = [(c-1,k+4)] := by
      rw [List.getD_eq_getElem _ _ bc]
      have e : c = c-1+1 := by omega
      conv => lhs; arg 2; rw [e]
      simp [W,ladder]
    have same : scan [(c-1,k+4)] Q = [(c-1,k+4)] := by
      apply R5KFairSpan.scanHigh (R:=[(c-1,k+4)]) (a:=b) lo
      intro x hx
      rcases List.mem_append.mp hx with h|h
      · exact ok _ h
      obtain rfl := List.mem_singleton.mp h; exact le_rfl
    have start : push c 0 Q = Q := by simp [push,QB.shift]
    change History k (W ++ blocks W c Q 1) at cut
    simp only [blocks,List.range_one,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      Nat.zero_mul,if_neg pos.ne',donor,same,start] at cut
    rw [← List.singleton_append,← List.append_assoc] at cut
    have step := erase cut (by simp [W,ladder])
    have endrow : push c ((0+1)*(W.length-c)) [(c-1,k+4)] = [(c-1,k+4)] := by
      simp [push,QB.shift,show ¬ c ≤ c-1 by omega]
    rw [endrow] at step
    simpa only [word,body,snoc,List.length_append,List.length_singleton,Nat.sub_sub,
      Q,W,P,c] using step

theorem below (k n : ℕ) (L : List ℕ) (small : ∀ x ∈ L, x < k+4) :
    Inner.print k (word k n L) < J (n+2) := by
  cases L with
  | nil =>
    rw [show word k n [] = ladder k (n+1) by simp [word,body,row,ladder_next],ladder_key]
    exact prices (by omega)
  | cons a L =>
    rw [← ladder_key k,ladder_next,ladder_next,List.append_assoc]
    exact head_lt k (W:=ladder k n) (by simp [ladder]) (small a List.mem_cons_self)
      (n+1) (row n L ++ [(n+1-(a::L).length,k+4)]) [] [] [[(n+2,k+4)]]

theorem row_lex (h : List.Lex (· < ·) L M) (e : L.length = M.length)
    (c : ℕ) : ∃ P x y R S j, x < y ∧ row c L = P ++ (j,x)::R ∧ row c M = P ++ (j,y)::S := by
  induction h generalizing c with
  | nil => simp at e
  | rel l => exact ⟨[],_,_,_,_,c,l,rfl,rfl⟩
  | @cons a L M _ ih =>
    obtain ⟨P,x,y,R,S,j,l,r,s⟩ := ih (by simpa using e) (c-1)
    exact ⟨(c,a)::P,x,y,R,S,j,l,by rw [row,r,List.cons_append],by rw [row,s,List.cons_append]⟩

theorem mono (k n : ℕ) (h : List.Lex (· < ·) L M) (e : L.length = M.length) :
    Inner.print k (word k n L) < Inner.print k (word k n M) := by
  obtain ⟨P,x,y,R,S,j,l,r,s⟩ := row_lex h e (n+1)
  simp only [word,body,r,s,List.append_assoc,List.cons_append]
  suffices aux : ∀ b, x < b → ∀ T, Inner.print k (ladder k n ++ [P ++ (j,x)::(R ++ [(n+1-L.length,k+4)])]) <
      Inner.print k (ladder k n ++ [P ++ (j,b)::T]) from aux y l _
  intro b lt
  induction b,lt using Nat.le_induction with
  | base => exact fun _ => cheaper k (by simp [ladder]) _ _ _ _ _
  | succ _ _ ih => exact fun _ => (ih []).trans (cheaper k (by simp [ladder]) _ _ _ _ _)

theorem ofFnLex {N : ℕ} (u v : Fin N → ℕ) (a : Fin N) (eq : ∀ i < a, u i = v i)
    (lt : u a < v a) : List.Lex (· < ·) (List.ofFn u) (List.ofFn v) := by
  induction N with
  | zero => exact Fin.elim0 a
  | succ N ih =>
    rw [List.ofFn_succ,List.ofFn_succ]
    cases a using Fin.cases with
    | zero => exact .rel lt
    | succ a =>
      rw [eq 0 (Fin.succ_pos _)]
      exact .cons (ih _ _ a (fun i l => eq _ (Fin.succ_lt_succ_iff.mpr l)) lt)

theorem above (k n : ℕ) (L : List ℕ) : J n ≤ Inner.print k (word k n L) := by
  rw [← ladder_key k]; exact prefix_le k (by simp [ladder]) _

theorem cert (len : L.length ≤ n) (ord : L.Pairwise (· ≤ ·)) (small : ∀ x ∈ L, x < k+4) :
    Certificate k (Inner.print k (word k n L)) :=
  .history (history len ord small) (scopeKey _ _) ((show BTBMS.relKey 0 (price 0 4) ≤ J 0 by decide +kernel).trans
    ((prices.monotone (Nat.zero_le _)).trans (above k n L)))
end R5KPriceRanks.Ribbon
