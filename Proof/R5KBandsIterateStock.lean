import R5KPriceRanksBands

/-! 全部有限键长共用 J₀ 与 J₁ 之间的区间。 -/
set_option autoImplicit false
noncomputable section
namespace R5KBandsIterate
open R5KLowerRestart R5KLowerRestart.Inner R5KVarySeed R5KLiveKeys R5KLowerGap
open R5KPriceRanks.Ribbon (row snoc digit row_lex recolor literalWord)
variable {k m n c : ℕ} {L M : List ℕ}

def base (k n : ℕ) : Word := ladder k 0 ++ stock 1 (k+3) [(0,k+4)] n

def tail (k c : ℕ) : Row := [(c,k+3),(0,k+4)]

def packed (k n : ℕ) (L : List ℕ) : Word :=
  base k n ++ [row (n+1) L ++ tail k (n+1-L.length)]

theorem base_succ (k n : ℕ) : base k (n+1) = base k n ++ [tail k (n+1)] := by
  simp [base,stock,List.range_succ,tail,Nat.add_comm]

@[simp] theorem base_length (k n : ℕ) : (base k n).length = n+2 := by
  simp [base,stock,ladder,Nat.add_comm]; omega

theorem base_history (k n : ℕ) : History k (base k (n+1)) := by
  have h := ((first k 0).use (x:=k+3) (by omega)).copies n
  rw [base,stock_succ,← List.singleton_append,← List.append_assoc]
  simpa [rest] using h

theorem donor (l : 0 < c) (b : c ≤ n) : (base k n).getD (c+1) [] = tail k c := by
  rw [base,List.getD_append_right _ _ _ _ (by simp [ladder]; omega)]
  rw [List.getD_eq_getElem _ _ (by simp [stock,ladder]; omega)]
  simp [stock,ladder,tail]; omega

set_option maxHeartbeats 600000 in
theorem history (len : L.length ≤ n) (ord : L.Pairwise (· ≤ ·)) (small : ∀ x ∈ L, x < k+3) :
    History k (packed k n L) := by
  induction L using List.reverseRecOn with
  | nil => simpa [packed,row,base_succ] using base_history k n
  | append_singleton L b ih =>
    obtain ⟨a,_,t⟩ := List.pairwise_append.mp ord
    have lo : b < k+3 := small _ (by simp)
    have old := ih (by simp at len; omega) a (fun _ h => small _ (List.mem_append_left _ h))
    let W := base k n
    let P := row (n+1) L
    let c := n-L.length
    let Q := P ++ [(c+1,b)]
    have pos : 0 < c := by simp at len; unfold c; omega
    have bc : c+1 < W.length := by simp [W,c]
    have ok : ∀ x ∈ P, x.2 ≤ b := fun x m => t _ (digit m) b List.mem_cons_self
    rw [packed,show n+1-L.length = c+1 by unfold c; omega] at old
    have cut := History.cut (W:=W) (P:=P) (c:=c+1) (a:=k+3) (B:=[(0,k+4)]) (b:=b) (n:=1)
      old bc lo ok (by decide)
    have same : scan (tail k c) Q = tail k c := by
      apply R5KFairSpan.scanHigh (a:=b) (R:=tail k c) lo
      intro x hx
      rcases List.mem_append.mp hx with h|h
      · exact ok _ h
      obtain rfl := List.mem_singleton.mp h; exact le_rfl
    have start : push (c+1) 0 Q = Q := by simp [push,QB.shift]
    change History k (W ++ blocks W (c+1) Q 1) at cut
    have d : W.getD (c+1) [] = tail k c := donor pos (Nat.sub_le ..)
    simp only [blocks,List.range_one,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      Nat.zero_mul,if_neg (Nat.succ_ne_zero c),d,same,start] at cut
    rw [← List.singleton_append,← List.append_assoc] at cut
    have step := erase cut (by simp [W])
    have endrow (i) : push (c+1) i (tail k c) = tail k c := by simp [push,tail,QB.shift]
    rw [endrow] at step
    rw [packed,snoc,List.length_append,List.length_singleton,
      show n+1-L.length = c+1 by unfold c; omega,show n+1-(L.length+1) = c by unfold c; omega]
    exact step

theorem above (k n : ℕ) (L : List ℕ) : J 0 ≤ Inner.print k (packed k n L) := by
  rw [← ladder_key k,packed,base,List.append_assoc]; exact prefix_le k (by simp [ladder]) _

theorem below (k n : ℕ) (L : List ℕ) : Inner.print k (packed k (n+1) L) < J 1 := by
  rw [← ladder_key k,ladder_next,packed,base,stock_succ,List.append_assoc,List.cons_append]
  exact head_lt k (by simp [ladder]) (by omega : k+3 < k+4) _ _ _ _ _

theorem longer (h : n < m) (L : List ℕ) (small : ∀ x ∈ L, x < k+3) (M : List ℕ) :
    Inner.print k (packed k n L) < Inner.print k (packed k m M) := by
  have inc : StrictMono (fun i => Inner.print k (base k i)) := by
    apply strictMono_nat_of_lt_succ
    intro i; rw [base_succ]; exact extend k (by simp) _ _
  refine lt_of_le_of_lt (b:=Inner.print k (base k m)) ?_ (extend k (by simp) _ _)
  apply le_trans _ (inc.monotone (show n+1 ≤ m from h))
  rw [base_succ,packed]
  cases L with
  | nil => exact le_rfl
  | cons x L =>
    rw [row,List.cons_append]
    exact (head_lt k (by simp) (small x List.mem_cons_self) _ _ _ _ _).le
theorem mono (k n : ℕ) (h : List.Lex (· < ·) L M) (e : L.length = M.length) :
    Inner.print k (packed k n L) < Inner.print k (packed k n M) := by
  obtain ⟨P,x,y,R,S,j,l,r,s⟩ := row_lex h e (n+1)
  simp only [packed,r,s,List.append_assoc,List.cons_append]
  suffices aux : ∀ b, x < b → ∀ T, Inner.print k (base k n ++ [P ++ (j,x)::(R ++ tail k (n+1-L.length))]) <
      Inner.print k (base k n ++ [P ++ (j,b)::T]) from aux y l _
  intro b lt
  induction b,lt using Nat.le_induction with
  | base => exact fun _ => cheaper k (by simp) _ _ _ _ _
  | succ _ _ ih => exact fun _ => (ih []).trans (cheaper k (by simp) _ _ _ _ _)

theorem literal {z : ℕ → ℕ} (l : ∀ a, a < k → z a < m) (n : ℕ) (L : List ℕ) :
    rename z (Inner.print k (packed k n L)) = Inner.print m (packed m n (L.map (recolor k m z))) := by
  have e : recolor k m z (k+4) = m+4 := by simp [recolor]
  have f : recolor k m z (k+3) = m+3 := by simp [recolor]
  have p (c : ℕ) : paint (recolor k m z) (row c L) = row c (L.map (recolor k m z)) := by
    induction L generalizing c with
    | nil => rfl
    | cons a L ih => rw [row,List.map_cons,row,← ih]; rfl
  rw [literalWord l]
  simp [packed,base,ladder,stock,tail,paint,List.map_map,Function.comp_def,e,f]
  unfold paint at p
  rw [p]
end R5KBandsIterate
