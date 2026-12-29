import R5KBandsForceRibbon

/- 从 Moving 的逐键构造推广到任意起边，包括端点不早于 a 的情形。 -/
set_option autoImplicit false
noncomputable section
namespace R5KBandsForce.Native
open R5KLowerRestart R5KLowerRestart.Route R5KLowerRestart.FairRun R5KLowerRestart.Price
open OmegaY.PTO OmegaY.Keys R5KFullRoute
open R5KPriceRanks.Ribbon (Bound limit ok values digitOf ofFnLex digit_lt)
open R5KBandsForce.Ribbon
open scoped Classical

abbrev C := D
abbrev val (x : C) : X := x.val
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
  have hi : Price.mark < p := (R5KLowerGap.between 0).1.trans_le (lower _ _ _)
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

theorem ceiling (j : ℕ) (q : Tag K) (v : X → ℕ) : fee j q v < R5KLowerGap.J 1 :=
  (half j (ok q (v ∘ val))).trans_lt (roof _ _)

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
  · refine ⟨0,fun n _ => ?_⟩
    let v (x : C) := FairRun.route.pos (val x) n
    let k := limit t v + limit q v
    change amount t j (limit t v) v < amount q i (limit q v) v
    rw [amount_same j (ok t v) (show limit t v ≤ k from Nat.le_add_right ..),
      amount_same i (ok q v) (show limit q v ≤ k from Nat.le_add_left ..)]
    exact band l ((ok t v).up (Nat.le_add_right ..)) q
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

abbrev Rel {K : ℕ} (r j : ℕ) (q : Tag K) (x y : C) :=
  j < r ∧ Fits q x ∧ FairRun.route.Edge (val x) (val y) (fee j q)

set_option maxHeartbeats 600000 in
def make (K r : ℕ) (p E : C) (h : FairRun.route.Edge (val p) (val E) (fun _ => R5KLowerGap.J 1)) :
    Bands K r C where
  R := Rel r
  p := p
  E := E
  lt := h.lt
  valid := fun ⟨j,f,e⟩ => ⟨j,f,e.lt⟩
  weaken := by
    rintro i q t x y ⟨a,_,e⟩ f l
    refine ⟨a,f,?_⟩
    rcases l.lt_or_eq with m|rfl
    · exact e.lower fair (legal f) (cheaper (.inr ⟨rfl,m⟩))
    exact e
  initial := by
    intro j l
    refine ⟨l,high_fits _,h.lower fair (legal (high_fits _)) ⟨0,fun t _ => ?_⟩⟩
    exact ceiling j (high K C) _
  reflect := by
    rintro n u c i q y mono below ⟨_,_,ctrl⟩
    let L := (Finset.univ : Finset (Fin n)).toList.map (fun a => val (u a))
    let I := (Finset.univ : Finset (Fin r × Template K n × Fin n × Fin n)).filter
      (fun w => Rel r w.1 (eval w.2.1 u) (u w.2.2.1) (u w.2.2.2))
    let T := (Finset.univ : Finset (Fin r × Template K n × Fin n)).filter
      (fun w => Earlier w.1 (eval w.2.1 u) i q ∧ Rel r w.1 (eval w.2.1 u) (u w.2.2) y)
    let left := fun w : Fin r × Template K n × Fin n × Fin n =>
      (val (u w.2.2.1),val (u w.2.2.2),fee w.1 (eval w.2.1 u))
    let last := fun w : Fin r × Template K n × Fin n => (val (u w.2.2),fee w.1 (eval w.2.1 u))
    have mem (a) : val (u a) ∈ L := List.mem_map.mpr ⟨a,by simp,rfl⟩
    have lt : ∀ x ∈ L, x < val y := by
      intro x m; obtain ⟨a,_,rfl⟩ := List.mem_map.mp m; exact below a
    have int : ∀ e ∈ I.toList.map left, FairRun.route.Edge e.1 e.2.1 e.2.2 ∧ e.2.1 < val y := by
      intro e m; obtain ⟨w,k,rfl⟩ := List.mem_map.mp m
      exact ⟨(Finset.mem_filter.mp (Finset.mem_toList.mp k)).2.2.2,below _⟩
    have ends : ∀ e ∈ T.toList.map last, FairRun.route.Edge e.1 (val y) e.2 ∧
        FairRun.route.Cheaper e.2 (fee i q) := by
      intro e m; obtain ⟨w,k,rfl⟩ := List.mem_map.mp m
      obtain ⟨l,b⟩ := (Finset.mem_filter.mp (Finset.mem_toList.mp k)).2
      exact ⟨b.2.2,cheaper l⟩
    obtain ⟨g,z⟩ := Route.batch fair ctrl L lt _ int _ ends
    have low (a) := z.below _ (mem a)
    let v (a) : C := ⟨g (val (u a)),(low a).trans (u c).property⟩
    have vm : StrictMono v := fun a b l => z.mono _ (mem a) _ (mem b) (mono l)
    refine ⟨v,vm,low,fun a l => Subtype.ext (z.fixed _ (mem a) (mono l)),?_,?_⟩
    · rintro j s a b ⟨jr,m,e⟩
      refine ⟨jr,fits_move mono vm m,?_⟩
      have tr := z.edges (left (⟨j,jr⟩,s,a,b)) (List.mem_map.mpr
        ⟨_,Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,jr,m,e⟩),rfl⟩)
      change FairRun.route.Edge (val (v a)) (val (v b)) (Route.act g (fee j (eval s u))) at tr
      rwa [natural u v g (fun _ => rfl)] at tr
    rintro j s a l ⟨jr,m,e⟩
    refine ⟨jr,fits_move mono vm m,?_⟩
    have tr := z.terminal (last (⟨j,jr⟩,s,a)) (List.mem_map.mpr
      ⟨_,Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,l,jr,m,e⟩),rfl⟩)
    change FairRun.route.Edge (val (v a)) (val (u c)) (Route.act g (fee j (eval s u))) at tr
    rwa [natural u v g (fun _ => rfl)] at tr

open OmegaY.PTO.Gap

theorem real {r : ℕ} {p v : C} (h : graph.edge (R5KLowerGap.J 1) p.val v.val)
    (e : (saturate (make K r p v h)).R j q x y) :
    FairRun.route.E (fee j q) (val x) (val y) := by
  induction e with
  | single a => exact .single a.1.2.2
  | tail _ a ih => exact .tail ih a.1.2.2

#print axioms make
#print axioms real
end R5KBandsForce.Native
