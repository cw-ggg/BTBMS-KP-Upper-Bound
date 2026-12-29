import R5KBandsIterateStock
/-! 以下价格读法沿用 R5KPriceRanksLiteral 和 Moving 的有限支撑排序。 -/
set_option autoImplicit false
noncomputable section
namespace R5KBandsIterate
open R5KLowerRestart R5KLowerRestart.Inner R5KVarySeed R5KLiveKeys R5KLowerGap BTBMS
open R5KPriceRanks.Ribbon (Bound values digitOf ok limit ofFnLex digit_lt recolor)
variable {k m n : ℕ} {z : ℕ → ℕ}
variable {S : Type} {K : ℕ} {q : OmegaY.Keys.Key K S} {u v : S → ℕ}

theorem small (h : Bound q u k) : ∀ a ∈ values q k u, a < k+3 := by
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  cases e : q i with
  | top => change k+1 < _; omega
  | coe x => change u x+1 < _; have := h i x e; omega
def amount (q : OmegaY.Keys.Key K S) (j k : ℕ) (u : S → ℕ) :=
  Inner.print k (packed k (K+2*j+1) (values q k u))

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
  refine .history (history (by simp [values]; omega) ?_ (small h)) (scopeKey _ _)
    ((show relKey 0 (price 0 4) ≤ J 0 by decide +kernel).trans (above _ _ _))
  apply List.pairwise_ofFn.mpr
  intro i d l
  rcases (s l.le).lt_or_eq with b|b
  · exact (digit_lt b (h i) (rise i d)).le
  exact le_of_eq (congrArg (digitOf k u) b)
end R5KBandsIterate

namespace R5KBandsIterate
open R5KLowerRestart R5KLowerRestart.Route R5KLowerRestart.FairRun R5KLowerRestart.Price
open OmegaY.PTO OmegaY.Keys R5KFullRoute
open R5KPriceRanks.Moving (C val Tag visible mem)
open R5KPriceRanks.Ribbon (Bound values digitOf ok limit ofFnLex digit_lt)
open scoped Classical
variable {K n i j : ℕ} {q t : Tag K} {x y : C}
def fee (j : ℕ) (q : Tag K) : Cost X := fun v =>
  amount q j (limit q (v ∘ val)) (v ∘ val)

theorem expected {u : C → ℕ} {k : ℕ} (j : ℕ) (h : Bound q u k) (v : X → ℕ)
    (z : ℕ → ℕ) (e : ∀ i (x : C), q i = ↑x → z (u x) = v (val x)) :
    rename z (amount q j k u) = fee j q v := amount_read j h (ok q (v ∘ val)) e

theorem legal (h : Fits q x) : FairRun.route.Legal (val x) (fee j q) := by
  let S := visible q
  let e := S.orderIsoOfFin rfl
  let u (a : C) := if ha : a ∈ S then (e.symm ⟨a,ha⟩).val else 0
  let f (i : ℕ) := if hi : i < S.card then val (e ⟨i,hi⟩).val else val x
  have b : Bound q u S.card := by
    intro i a ha
    simp only [u,dif_pos (show a ∈ S from (mem q a).mpr ⟨i,ha⟩)]
    exact Fin.isLt _
  have a := amount_cert j b h.1 (by
    intro i d y z hy hz l
    rw [show u y = _ from dif_pos (show y ∈ S from (mem q y).mpr ⟨i,hy⟩),
        show u z = _ from dif_pos (show z ∈ S from (mem q z).mpr ⟨d,hz⟩)]
    exact e.symm.strictMono l)
  let p : Price := ⟨_,_,a⟩
  have hi : Price.mark < p := (R5KLowerGap.between 0).1.trans_le (above _ _ _)
  have eq : fee j q = roll f p := by
    funext v
    apply Eq.symm
    apply expected j b v (v ∘ f)
    intro i y hy
    have t : y ∈ S := (mem q y).mpr ⟨i,hy⟩
    simp [f,u,t]
  rw [eq]
  refine legal_roll f a hi ?_ ?_
  · intro i d l t
    rw [show f i = _ from dif_pos (l.trans t),show f d = _ from dif_pos t]
    exact e.strictMono l
  intro i l
  rw [show f i = _ from dif_pos l]
  obtain ⟨d,w⟩ := (mem q _).mp (e ⟨i,l⟩).property
  exact h.2 d _ w

theorem roof (j : ℕ) (q : Tag K) (v : X → ℕ) : fee j q v < R5KLowerGap.J 1 :=
  below _ _ _
theorem natural (u v : Fin n → C) (g : X → X) (eq : ∀ i, g (val (u i)) = val (v i))
    (j : ℕ) (s : Template K n) : act g (fee j (eval s u)) = fee j (eval s v) := by
  funext w
  have e (k : ℕ) : values (eval s u) k ((w ∘ g) ∘ val) = values (eval s v) k (w ∘ val) := by
    apply congrArg List.ofFn; funext i
    simp only [OmegaY.Keys.eval,Pi.toLex_apply]
    cases s i with
    | none => rfl
    | some a => simp [digitOf,eq]
  have l : limit (eval s u) ((w ∘ g) ∘ val) = limit (eval s v) (w ∘ val) :=
    congrArg (Finset.univ.sup) (List.ofFn_injective (e 0))
  simp only [act,fee,amount,l,e]

theorem cheaper (l : OmegaY.PTO.Earlier j t i q) : FairRun.route.Cheaper (fee j t) (fee i q) := by
  let S := visible t ∪ visible q
  refine ⟨S.sup (fun x => (val x).born),fun n hn => ?_⟩
  let v (x : C) := FairRun.route.pos (val x) n
  let k := limit t v + limit q v
  have left : limit t v ≤ k := Nat.le_add_right ..
  have right : limit q v ≤ k := Nat.le_add_left ..
  change amount t j (limit t v) v < amount q i (limit q v) v
  rw [amount_same j (ok t v) left,amount_same i (ok q v) right]
  rcases l with l|⟨rfl,d,a,h⟩
  · exact longer (by omega) _ (small ((ok t v).up left)) _
  apply mono _ _ _ (by simp [values])
  apply ofFnLex _ _ d (fun i l => congrArg (digitOf k v) (a i l))
  apply digit_lt h (((ok t v).up left) d)
  intro x y tx qy l
  have born (z) (m : z ∈ S) : (val z).born ≤ n :=
    (Finset.le_sup (f:=fun z => (val z).born) m).trans hn
  exact (lt_at (born x (Finset.mem_union_left _ ((mem _ _).mpr ⟨d,tx⟩)))
    (born y (Finset.mem_union_right _ ((mem _ _).mpr ⟨d,qy⟩)))).mp l
end R5KBandsIterate
