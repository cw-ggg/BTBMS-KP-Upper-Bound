import R5KPriceRanksLiteral
set_option autoImplicit false
noncomputable section
namespace R5KPriceRanks.Moving
open R5KLowerRestart R5KLowerRestart.Route R5KLowerRestart.FairRun R5KLowerRestart.Price
open OmegaY.PTO OmegaY.Keys R5KFullRoute Ribbon
open scoped Classical

abbrev C := Set.Iio graph.a
abbrev val (x : C) : X := x.val.val
abbrev Tag (K : ℕ) := Key K C
variable {K n i j : ℕ} {q t : Tag K} {x y : C}

def fee (j : ℕ) (q : Tag K) : Cost X := fun v =>
  amount q j (limit q (v ∘ val)) (v ∘ val)

theorem expected {u : C → ℕ} {k : ℕ} (j : ℕ) (h : Bound q u k) (v : X → ℕ)
    (z : ℕ → ℕ) (e : ∀ i (x : C), q i = ↑x → z (u x) = v (val x)) :
    rename z (amount q j k u) = fee j q v := amount_read j h (ok q (v ∘ val)) e

def visible (q : Tag K) : Finset C := Finset.univ.biUnion fun i => Option.toFinset (q i)

theorem mem (q : Tag K) (x : C) : x ∈ visible q ↔ ∃ i, q i = ↑x := by
  simp [visible]
  apply exists_congr; intro a
  change x ∈ Option.toFinset (q a) ↔ (q a : Option C) = some x
  cases q a with
  | top => change x ∈ (∅ : Finset C) ↔ none = some x; simp
  | coe z => change x ∈ ({z} : Finset C) ↔ some z = some x; simp [eq_comm]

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
  have hi : Price.mark < p := (R5KLowerGap.between (K+2*j)).1.trans_le (above _ _ _)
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

theorem floor (j : ℕ) (q : Tag K) (v : X → ℕ) : R5KLowerGap.J (K+2*j) ≤ fee j q v :=
  above _ _ _

theorem roof (j : ℕ) (q : Tag K) (v : X → ℕ) : fee j q v < R5KLowerGap.J (K+2*j+2) :=
  Ribbon.below _ _ _ (ok q (v ∘ val)).small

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
  rcases l with l|⟨rfl,d,a,h⟩
  · exact ⟨0,fun _ _ => (roof j t _).trans_le ((R5KLowerGap.prices.monotone
      (show K+2*j+2 ≤ K+2*i by omega)).trans (floor i q _))⟩
  let S := visible t ∪ visible q
  refine ⟨S.sup (fun x => (val x).born),fun n hn => ?_⟩
  let v (x : C) := FairRun.route.pos (val x) n
  let k := limit t v + limit q v
  have left : limit t v ≤ k := Nat.le_add_right ..
  have right : limit q v ≤ k := Nat.le_add_left ..
  change amount t j (limit t v) v < amount q j (limit q v) v
  rw [amount_same j (ok t v) left,amount_same j (ok q v) right]
  apply mono _ _ _ (by simp [values])
  apply ofFnLex _ _ d (fun i l => congrArg (digitOf k v) (a i l))
  apply digit_lt h (((ok t v).up left) d)
  intro x y tx qy l
  have born (z) (m : z ∈ S) : (val z).born ≤ n :=
    (Finset.le_sup (f:=fun z => (val z).born) m).trans hn
  exact (lt_at (born x (Finset.mem_union_left _ ((mem _ _).mpr ⟨d,tx⟩)))
    (born y (Finset.mem_union_right _ ((mem _ _).mpr ⟨d,qy⟩)))).mp l
end R5KPriceRanks.Moving
