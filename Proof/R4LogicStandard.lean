import R4LogicRead
import Mathlib.Logic.Godel.GodelBetaFunction

/-! Positive direction for actual successful computations. The only use of
Gödel's β lemma is over external naturals. -/
namespace R4Logic
open OmegaY.PTO.Gap OneY.PairPTO OneY.PairPTO.ACA R3Logic
open Nat.Partrec (Code)

def std : Data ℕ where
  z := 0
  s := Nat.succ
  add := Nat.add
  mul := Nat.mul
  lt := Nat.lt
  pair := Nat.pair
  law := by
    intro x y
    change (x < y → y*y+x = Nat.pair x y) ∧ (¬x < y → x*x+x+y = Nat.pair x y)
    exact ⟨fun h => (if_pos h).symm,fun h => (if_neg h).symm⟩

theorem std_cell (b h k v : ℕ) : std.cell b h k v ↔ b % ((k+1)*h+1) = v := by
  change (∃ m t l q d : ℕ, m = k+1 ∧ m*h = t ∧ l = t+1 ∧ v < l ∧ q*l = d ∧ d+v = b) ↔ _
  constructor
  · rintro ⟨_,_,_,q,_,rfl,rfl,rfl,l,rfl,rfl⟩
    rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt l]
  rintro rfl
  let m := (k+1)*h+1
  exact ⟨_,_,_,b/m,_,rfl,rfl,rfl,Nat.mod_lt _ (Nat.succ_pos _),rfl,by
    change b/m*m+b%m = b
    rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]⟩

theorem encode_history {i : ℕ} (s : Fin (i+1) → ℕ) :
    ∃ b h, ∀ (k : Fin (i+1)) (v : ℕ), std.cell b h k.val v ↔ s k = v := by
  let l := List.ofFn s
  let t := Nat.unpair (Nat.unbeta l)
  refine ⟨t.1,t.2,fun k v => ?_⟩
  rw [std_cell]
  change Nat.beta (Nat.unbeta l) k.val = v ↔ _
  have len : l.length = i+1 := List.length_ofFn
  have q := Nat.beta_unbeta_coe l ⟨k.val,len.symm ▸ k.isLt⟩
  change Nat.beta (Nat.unbeta l) k.val = l[k.val]'(by rw [len]; exact k.isLt) at q
  rw [q]
  simp only [l,List.getElem_ofFn]

/-- Every earlier call is defined. This uses the actual bind, so a
divergent prefix cannot be silently passed over. -/
theorem prefix_total (c d : Code) (a i y : ℕ)
    (ok : y ∈ (c.prec d).eval (Nat.pair a i)) :
    ∀ k ≤ i, ∃ v, v ∈ (c.prec d).eval (Nat.pair a k) := by
  induction i generalizing y with
  | zero =>
    intro k l
    obtain rfl := Nat.eq_zero_of_le_zero l
    exact ⟨y,ok⟩
  | succ i ih =>
    intro k l
    rcases Nat.eq_or_lt_of_le l with rfl|h
    · exact ⟨y,ok⟩
    rw [Code.eval_prec_succ] at ok
    obtain ⟨u,h₀,_⟩ := Part.mem_bind_iff.mp ok
    exact ih _ h₀ k (Nat.le_of_lt_succ h)

theorem standard_prec (c d : Code)
    (hc : ∀ x y, y ∈ c.eval x → std.exec c x y)
    (hd : ∀ x y, y ∈ d.eval x → std.exec d x y)
    (a i y : ℕ) (ok : y ∈ (c.prec d).eval (Nat.pair a i)) :
    std.exec (c.prec d) (Nat.pair a i) y := by
  choose s hs using fun k : Fin (i+1) => prefix_total c d a i y ok k.val (Nat.le_of_lt_succ k.isLt)
  obtain ⟨b,h,r⟩ := encode_history s
  rw [Data.exec]
  refine ⟨a,i,b,h,rfl,⟨s 0,(r 0 _).mpr rfl,hc _ _ ?_⟩,?_,?_⟩
  · simpa only [Fin.val_zero,Code.eval_prec_zero] using hs 0
  · intro k l u t
    change k < i at l
    let m : Fin (i+1) := ⟨k,by omega⟩
    let n : Fin (i+1) := ⟨k+1,by omega⟩
    obtain rfl := (r m _).mp t
    have j : s n ∈ (c.prec d).eval (Nat.pair a (k+1)) := hs n
    rw [Code.eval_prec_succ] at j
    obtain ⟨v,hv,step⟩ := Part.mem_bind_iff.mp j
    obtain rfl := Part.mem_unique (hs m) hv
    exact ⟨_,(r n _).mpr rfl,hd _ _ step⟩
  intro v t
  exact ((r (Fin.last i) _).mp t).symm.trans (Part.mem_unique (hs (Fin.last i)) ok)

theorem standard_search (c : Code) (hc : ∀ x y, y ∈ c.eval x → std.exec c x y)
    (a m y : ℕ) (ok : y ∈ c.rfind'.eval (Nat.pair a m)) :
    std.exec c.rfind' (Nat.pair a m) y := by
  rw [Code.eval.eq_8,Nat.unpaired,Nat.unpair_pair] at ok
  obtain ⟨n,h,rfl⟩ := (Part.mem_map_iff _).mp ok
  obtain ⟨z,e,t⟩ := (Part.mem_map_iff _).mp (Nat.rfind_spec h)
  have hz : z = 0 := of_decide_eq_true t
  subst z
  rw [Data.exec]
  refine ⟨a,m,rfl,show ¬ n+m < m by omega,hc _ _ e,?_⟩
  intro k lo hi
  change ¬k < m at lo
  change k < n+m at hi
  obtain ⟨v,j,p⟩ := (Part.mem_map_iff _).mp (Nat.rfind_min h (show k-m < n by omega))
  rw [Nat.sub_add_cancel (Nat.le_of_not_lt lo)] at j
  exact ⟨v,hc _ _ j,of_decide_eq_false p⟩

theorem standard_exec (p : Code) (x y : ℕ) (ok : y ∈ p.eval x) : std.exec p x y := by
  induction p generalizing x y with
  | zero | succ => exact Part.mem_some_iff.mp ok
  | left =>
    obtain rfl := Part.mem_some_iff.mp ok
    exact ⟨(Nat.unpair x).2,(Nat.pair_unpair x).symm⟩
  | right =>
    obtain rfl := Part.mem_some_iff.mp ok
    exact ⟨(Nat.unpair x).1,(Nat.pair_unpair x).symm⟩
  | pair c d hc hd =>
    change y ∈ (c.eval x).bind (fun u => (d.eval x).map (Nat.pair u)) at ok
    obtain ⟨u,s,t⟩ := Part.mem_bind_iff.mp ok
    obtain ⟨v,g,rfl⟩ := (Part.mem_map_iff _).mp t
    exact ⟨u,v,hc _ _ s,hd _ _ g,rfl⟩
  | comp c d hc hd =>
    obtain ⟨u,s,t⟩ := Part.mem_bind_iff.mp ok
    exact ⟨u,hd _ _ s,hc _ _ t⟩
  | prec c d hc hd =>
    rw [← Nat.pair_unpair x] at ok ⊢
    exact standard_prec c d hc hd _ _ _ ok
  | rfind' c hc =>
    rw [← Nat.pair_unpair x] at ok ⊢
    exact standard_search c hc _ _ _ ok

theorem standard_test (p i j : ℕ) (h : standard p i j) : std.test p i j :=
  standard_exec _ _ _ (Code.evaln_complete.mpr h)

theorem standard_edge (Q : Declared.Order) (i j : ℕ)
    (h : Descent.restrict standard Q.dom Q.rel i j) : std.edge Q i j := by
  have dom (d : Option ℕ) (x : ℕ) (t : Descent.inside standard d x) :
      Descent.inside std.test d x := by
    cases d with
    | none => trivial
    | some p => exact standard_test p x x t
  exact ⟨dom _ _ h.1,dom _ _ h.2.1,standard_test _ _ _ h.2.2⟩

#print axioms encode_history
#print axioms standard_exec
#print axioms standard_edge
end R4Logic
