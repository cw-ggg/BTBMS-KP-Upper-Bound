import R5KPriceRanksBands
set_option autoImplicit false
noncomputable section
namespace R5KBandsAudit
open R5KLowerRestart R5KLowerRestart.Inner R5KVarySeed R5KLiveKeys R5KLowerGap BTBMS
open R5KPriceRanks.Ribbon
variable {k m n : ℕ} {L M : List ℕ} {z : ℕ → ℕ}

/-- 先做一次单列切割，保留原历史中的所有数字。 -/
theorem liftHistory {U : Word} (h : History k U) : History (k+1) U := by
  induction h with
  | start =>
    have t := History.cut (i:=k+1) (W:=[[]]) (P:=[]) (c:=0) (a:=k+1+5) (B:=[])
      (b:=k+5) (n:=1) .start (by decide) (by omega) (by simp) (by decide)
    simpa [blocks,push,QB.shift] using t
  | drop _ l ih => exact .drop ih l
  | cut _ l e s p ih => exact .cut ih l e s p

def rungKey (n : ℕ) := Inner.print 1 (ladder 0 n)

theorem rung_read (k n : ℕ) : Inner.print (k+1) (ladder k n) = rungKey n := by
  simp [rungKey,Inner.print,ladder,List.zipIdx_map,List.map_map,Function.comp_def,letter]

theorem rung_inc : StrictMono rungKey := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [rungKey,rungKey,ladder_next]
  exact extend _ (by simp [ladder]) _ _

theorem wide (k n : ℕ) (L : List ℕ) : rungKey n ≤ Inner.print (k+1) (word k n L) := by
  rw [← rung_read k]
  exact prefix_le _ (by simp [ladder]) _

theorem cap (n : ℕ) : rungKey n < J 0 := by
  rw [← ladder_key 1,rungKey]
  simp only [ladder,List.range_succ_eq_map,List.map_cons,List.map_map]
  exact head_lt 1 (W:=[[]]) (by decide) (by decide : 4 < 5) 0 [] [] _ []

-- 以下比较沿用 Ribbon 的行分解，读字母的参数改为 k+1。
theorem narrow (k n : ℕ) (L : List ℕ) (small : ∀ x ∈ L, x < k+4) :
    Inner.print (k+1) (word k n L) < rungKey (n+2) := by
  cases L with
  | nil =>
    rw [show word k n [] = ladder k (n+1) by simp [word,body,row,ladder_next],rung_read]
    exact rung_inc (by omega)
  | cons a L =>
    rw [← rung_read k,ladder_next,ladder_next,List.append_assoc]
    exact head_lt (k+1) (W:=ladder k n) (by simp [ladder]) (small a List.mem_cons_self)
      (n+1) (row n L ++ [(n+1-(a::L).length,k+4)]) [] [] [[(n+2,k+4)]]

theorem lex (k n : ℕ) (h : List.Lex (· < ·) L M) (e : L.length = M.length) :
    Inner.print (k+1) (word k n L) < Inner.print (k+1) (word k n M) := by
  obtain ⟨P,x,y,R,S,j,l,r,s⟩ := row_lex h e (n+1)
  simp only [word,body,r,s,List.append_assoc,List.cons_append]
  suffices aux : ∀ b, x < b → ∀ T, Inner.print (k+1) (ladder k n ++ [P ++ (j,x)::(R ++ [(n+1-L.length,k+4)])]) <
      Inner.print (k+1) (ladder k n ++ [P ++ (j,b)::T]) from aux y l _
  intro b lt
  induction b,lt using Nat.le_induction with
  | base => exact fun _ => cheaper (k+1) (by simp [ladder]) _ _ _ _ _
  | succ _ _ ih => exact fun _ => (ih []).trans (cheaper (k+1) (by simp [ladder]) _ _ _ _ _)

theorem rekey (l : ∀ a, a < k+1 → z a < m+1) (n : ℕ) (L : List ℕ) :
    rename z (Inner.print (k+1) (word k n L)) = Inner.print (m+1) (word m n (L.map (recolor (k+1) (m+1) z))) := by
  have e : recolor (k+1) (m+1) z (k+4) = m+4 := by simp [recolor]
  have base : (ladder k n).map (paint (recolor (k+1) (m+1) z)) = ladder m n := by
    simp [ladder,paint,List.map_map,Function.comp_def,e]
  have rows (c : ℕ) : paint (recolor (k+1) (m+1) z) (row c L) = row c (L.map (recolor (k+1) (m+1) z)) := by
    induction L generalizing c with
    | nil => rfl
    | cons a L ih => rw [row,List.map_cons,row,← ih]; rfl
  rw [literalWord l,word,List.map_append,base,List.map_singleton,word]
  simp only [body,paint,List.map_append,List.map_singleton,List.length_map,e]
  rw [show (row (n+1) L).map _ = _ from rows (n+1)]

variable {S : Type} {K : ℕ} {q : OmegaY.Keys.Key K S} {u v : S → ℕ}

def bill (q : OmegaY.Keys.Key K S) (j k : ℕ) (u : S → ℕ) :=
  Inner.print (k+1) (word k (K+2*j) (values q (k+1) u))

theorem bill_move (j : ℕ) (h : Bound q u (k+1)) (l : ∀ a, a < k+1 → z a < m+1)
    (e : ∀ i (x : S), q i = ↑x → z (u x) = v x) : rename z (bill q j k u) = bill q j m v := by
  rw [bill,rekey l,bill]
  congr 2
  rw [values,values,List.map_ofFn]
  apply congrArg List.ofFn; funext i
  simp only [Function.comp_apply]
  cases a : q i with
  | top => simp [digitOf,recolor]
  | coe x => simp [digitOf,recolor,Nat.le_of_lt_succ (h i x a),e _ _ a]

theorem bill_same (j : ℕ) (h : Bound q u (k+1)) (l : k ≤ m) : bill q j k u = bill q j m u := by
  simpa only [unit] using bill_move (z:=id) (m:=m) (v:=u) j h (fun _ a => a.trans_le (Nat.succ_le_succ l))
    (fun _ _ _ => rfl)

theorem bill_read (j : ℕ) (h : Bound q u (k+1)) (w : Bound q v (m+1))
    (e : ∀ i (x : S), q i = ↑x → z (u x) = v x) : rename z (bill q j k u) = bill q j m v := by
  let b := (Finset.range (k+1)).sup z
  have l (a) (l : a < k+1) : z a < m+b+1 :=
    Nat.lt_succ_of_le ((Finset.le_sup (f:=z) (Finset.mem_range.mpr l)).trans (Nat.le_add_left ..))
  exact (bill_move j h l e).trans (bill_same _ w (Nat.le_add_right ..)).symm



theorem small (h : Bound q u (k+1)) : ∀ a ∈ values q (k+1) u, a < k+4 := by
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  cases e : q i with
  | top => change k+1+1 < _; omega
  | coe x => change u x+1 < _; have := h i x e; omega

theorem certified [LinearOrder S] (j : ℕ) (h : Bound q u (k+1)) (s : Monotone fun i => q i)
    (rise : ∀ i d (x y : S), q i = ↑x → q d = ↑y → x < y → u x < u y) :
    Certificate (k+1) (bill q j k u) := by
  refine .history (liftHistory (history (by simp [values]) ?_ (small h))) (scopeKey _ _)
    ((show BTBMS.relKey 0 (price 0 4) ≤ rungKey 0 by decide +kernel).trans
      ((rung_inc.monotone (Nat.zero_le _)).trans (wide k _ _)))
  apply List.pairwise_ofFn.mpr
  intro i d l
  rcases (s l.le).lt_or_eq with b|b
  · exact (digit_lt b (h i) (rise i d)).le
  exact le_of_eq (congrArg (digitOf (k+1) u) b)
end R5KBandsAudit
