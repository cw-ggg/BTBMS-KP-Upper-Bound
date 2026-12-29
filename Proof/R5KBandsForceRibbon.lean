import R5KPriceRanksBands
import OneYTruth.Gap.Exact

/- 加长 J₀ 之后的低头串，在同一单行依次刻入递增标签。 -/
set_option autoImplicit false
noncomputable section
namespace R5KBandsForce.Ribbon
open R5KLowerRestart R5KLowerRestart.Inner R5KVarySeed R5KLiveKeys R5KLowerGap
open R5KPriceRanks.Ribbon (row digit snoc row_lex)
variable {k c n b : ℕ} {L M : List ℕ}

def block (k i : ℕ) : Row := [(i+1,k+3),(0,k+4)]
def strip (k n : ℕ) : Word := ladder k 0 ++ (List.range n).map (block k)
def body (k n : ℕ) (L : List ℕ) := row (n+1) L ++ [(n+1-L.length,k+3),(0,k+4)]
def word (k n : ℕ) (L : List ℕ) := strip k n ++ [body k n L]

theorem next (k n : ℕ) : strip k (n+1) = strip k n ++ [block k n] := by
  simp [strip,List.range_succ]

theorem len (k n : ℕ) : (strip k n).length = n+2 := by simp [strip,ladder]

theorem long (k n : ℕ) : History k (strip k (n+1)) := by
  have h := ladder_history k 1
  rw [ladder_next] at h
  have t := History.cut (W:=ladder k 0) (P:=[]) (B:=[]) (c:=1) (a:=k+4) (b:=k+3) (n:=n+1)
    h (by simp [ladder]) (by omega) (by simp) (by omega)
  have eq : scan [(0,k+4)] [(1,k+3)] = [(0,k+4)] := by simp [scan]
  simpa [strip,blocks,ladder,eq,push,QB.shift,block,List.map_eq_flatMap,Nat.add_comm] using t

theorem donor (l : 0 < c) (u : c ≤ n) :
    (strip k n).getD (c+1) [] = [(c,k+3),(0,k+4)] := by
  rw [List.getD_eq_getElem _ _ (by rw [len]; omega)]
  unfold strip
  rw [List.getElem_append_right (by simp [ladder];omega)]
  simp [ladder,block,show c-1+1 = c by omega]

set_option maxHeartbeats 500000 in
theorem history (len : L.length ≤ n) (ord : L.Pairwise (· ≤ ·)) (small : ∀ x ∈ L, x < k+3) :
    History k (word k n L) := by
  induction L using List.reverseRecOn with
  | nil => simpa [word,body,row,next,block] using long k n
  | append_singleton L b ih =>
    obtain ⟨a,_,t⟩ := List.pairwise_append.mp ord
    have lo : b < k+3 := small _ (by simp)
    have old := ih (by simp at len; omega) a (fun _ h => small _ (List.mem_append_left _ h))
    let W := strip k n
    let P := row (n+1) L
    let c := n+1-L.length
    let Q := P ++ [(c,b)]
    have pos : 1 < c := by simp at len; unfold c; omega
    have bc : c < W.length := by unfold W; rw [Ribbon.len]; unfold c; omega
    have ok : ∀ x ∈ P, x.2 ≤ b := fun x m => t _ (digit m) b List.mem_cons_self
    have cut := History.cut (W:=W) (P:=P) (c:=c) (a:=k+3) (B:=[(0,k+4)]) (b:=b) (n:=1)
      old bc lo ok (by decide)
    have don : W.getD c [] = [(c-1,k+3),(0,k+4)] := by
      simpa [show c-1+1=c by omega] using donor (k:=k) (n:=n) (c:=c-1) (by omega) (by unfold c; omega)
    have same : scan [(c-1,k+3),(0,k+4)] Q = [(c-1,k+3),(0,k+4)] := by
      apply R5KFairSpan.scanHigh (R:=[(c-1,k+3),(0,k+4)]) (a:=b) lo
      intro x hx
      rcases List.mem_append.mp hx with h|h
      · exact ok _ h
      obtain rfl := List.mem_singleton.mp h; exact le_rfl
    have start : push c 0 Q = Q := by simp [push,QB.shift]
    change History k (W ++ blocks W c Q 1) at cut
    simp only [blocks,List.range_one,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      Nat.zero_mul,if_neg (show c ≠ 0 by omega),don,same,start] at cut
    rw [← List.singleton_append,← List.append_assoc] at cut
    have step := erase cut (by simp [W,Ribbon.len])
    have endrow : push c ((0+1)*(W.length-c)) [(c-1,k+3),(0,k+4)] = [(c-1,k+3),(0,k+4)] := by
      simp [push,QB.shift,show ¬ c ≤ c-1 by omega,show ¬ c ≤ 0 by omega]
    rw [endrow] at step
    simpa only [word,body,snoc,List.length_append,List.length_singleton,Nat.sub_sub,
      Q,W,P,c] using step


theorem lower (k n : ℕ) (L : List ℕ) : J 0 ≤ Inner.print k (word k n L) := by
  rw [← ladder_key k,word,strip,List.append_assoc]; exact prefix_le k (by simp [ladder]) _

theorem before (k n : ℕ) (ne : L ≠ []) (small : ∀ x ∈ L, x < k+3) :
    Inner.print k (word k n L) < Inner.print k (strip k (n+1)) := by
  cases L with
  | nil => contradiction
  | cons a L =>
    rw [next]; exact head_lt k (W:=strip k n) (by rw [len]; omega) (small a List.mem_cons_self)
      (n+1) (row n L ++ [(n+1-(a::L).length,k+3),(0,k+4)]) [(0,k+4)] [] []

theorem roof (k n : ℕ) : Inner.print k (strip k (n+1)) < J 1 := by
  rw [← ladder_key k,ladder_next,strip,List.range_succ_eq_map,List.map_cons]
  exact cheaper (U:=ladder k 0) (k:=k+3) k (by simp [ladder]) [] 1 [(0,k+4)] [] _

theorem monoStrip (k : ℕ) : Monotone fun n => Inner.print k (strip k n) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [next]; exact prefix_le k (by rw [len];omega) _
theorem mono (k n : ℕ) (h : List.Lex (· < ·) L M) (e : L.length = M.length) :
    Inner.print k (word k n L) < Inner.print k (word k n M) := by
  obtain ⟨P,x,y,R,S,j,l,r,s⟩ := row_lex h e (n+1)
  simp only [word,body,r,s,List.append_assoc,List.cons_append]
  suffices aux : ∀ b, x < b → ∀ T, Inner.print k (strip k n ++ [P ++ (j,x)::(R ++ [(n+1-L.length,k+3),(0,k+4)])]) <
      Inner.print k (strip k n ++ [P ++ (j,b)::T]) from aux y l _
  intro b lt
  induction b,lt using Nat.le_induction with
  | base => exact fun _ => cheaper k (by rw [len]; omega) _ _ _ _ _
  | succ _ _ ih => exact fun _ => (ih []).trans (cheaper k (by rw [len]; omega) _ _ _ _ _)


theorem cert (len : L.length ≤ n) (ord : L.Pairwise (· ≤ ·)) (small : ∀ x ∈ L, x < k+3) :
    Certificate k (Inner.print k (word k n L)) :=
  .history (history len ord small) (scopeKey _ _) ((show BTBMS.relKey 0 (price 0 4) ≤ J 0 by decide +kernel).trans
    (lower k n L))

open R5KPriceRanks.Ribbon (literalWord recolor literalRow Bound values digit_lt digitOf)
open BTBMS
variable {m : ℕ} {z : ℕ → ℕ}

theorem literal (l : ∀ a, a < k → z a < m) (n : ℕ) (L : List ℕ) :
    rename z (Inner.print k (word k n L)) = Inner.print m (word m n (L.map (recolor k m z))) := by
  rw [literalWord l,word,List.map_append,word]
  have e : recolor k m z (k+4) = m+4 := by simp [recolor]
  have d : recolor k m z (k+3) = m+3 := by simp [recolor]
  have base : (strip k n).map (paint (recolor k m z)) = strip m n := by
    simp [strip,ladder,paint,List.map_map,Function.comp_def,e,d,block]
  have rows (c : ℕ) : paint (recolor k m z) (row c L) = row c (L.map (recolor k m z)) := by
    induction L generalizing c with
    | nil => simp [row,paint]
    | cons a L ih => simp only [List.map_cons,row,paint] at *; rw [ih]
  rw [base,List.map_singleton]
  simp only [body,paint,List.map_append,List.map_cons,List.map_nil,e,d,List.length_map]
  rw [show (row (n+1) L).map _ = _ from rows (n+1)]
variable {S : Type} {K : ℕ} {q : OmegaY.Keys.Key K S} {u v : S → ℕ}
theorem small (h : Bound q u k) : ∀ a ∈ values q k u, a < k+3 := by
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

theorem amount_cert (j : ℕ) (h : Bound q u k) (s : Monotone fun i => q i)
    (rise : ∀ i d (x y : S), q i = ↑x → q d = ↑y → x < y → u x < u y) :
    Certificate k (amount q j k u) := by
  apply cert (by simp [values]) _ (small h)
  apply List.pairwise_ofFn.mpr
  intro i d l
  rcases (s l.le).lt_or_eq with b|b
  · exact (digit_lt b (h i) (rise i d)).le
  exact le_of_eq (congrArg (digitOf k u) b)

omit [LinearOrder S] in
theorem half (j : ℕ) (h : Bound q u k) :
    amount q j k u ≤ Inner.print k (strip k (K+2*j+1)) := by
  by_cases z : values q k u = []
  · simp only [amount,z,word,body,row,List.length_nil,Nat.sub_zero,List.nil_append,next,block]
    exact le_rfl
  exact (before k _ z (small h)).le


omit [LinearOrder S] in
theorem band {j i : ℕ} (l : j < i) (h : Bound q u k) (t : OmegaY.Keys.Key K S) :
    amount q j k u < amount t i k u := by
  have lt : Inner.print k (strip k (K+2*j+1)) < Inner.print k (strip k (K+2*j+1+1)) := by
    rw [next k (K+2*j+1)]; exact extend k (by rw [len];omega) _ _
  exact (half _ h).trans_lt (lt.trans_le (((monoStrip k) (show K+2*j+1+1 ≤ K+2*i by omega)).trans
    (prefix_le k (by rw [len];omega) _)))
end R5KBandsForce.Ribbon
