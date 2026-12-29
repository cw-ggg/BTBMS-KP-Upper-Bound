import R5KBandsAuditFee
set_option autoImplicit false
noncomputable section
namespace R5KBandsAudit
open R5KLowerRestart R5KLowerRestart.Route R5KLowerRestart.FairRun R5KLowerRestart.Price
open OmegaY.PTO OmegaY.Keys R5KFullRoute R5KPriceRanks.Ribbon
open scoped Classical

abbrev C := D
abbrev val (x : C) : X := x.val
abbrev Tag (K : ℕ) := Key K C
variable {K n i j : ℕ} {q t : Tag K} {x y : C}

def fee (j : ℕ) (q : Tag K) : Cost X := fun v =>
  bill q j (limit q (v ∘ val)) (v ∘ val)

theorem expected {u : C → ℕ} {k : ℕ} (j : ℕ) (h : Bound q u (k+1)) (v : X → ℕ)
    (z : ℕ → ℕ) (e : ∀ i (x : C), q i = ↑x → z (u x) = v (val x)) :
    rename z (bill q j k u) = fee j q v := bill_read j h ((ok q (v ∘ val)).up (Nat.le_succ _)) e

def visible (q : Tag K) : Finset C := Finset.univ.biUnion fun i => Option.toFinset (q i)

theorem mem (q : Tag K) (x : C) : x ∈ visible q ↔ ∃ i, q i = ↑x := by
  simp [visible]
  apply exists_congr; intro a
  change x ∈ Option.toFinset (q a) ↔ (q a : Option C) = some x
  cases q a with
  | top => change x ∈ (∅ : Finset C) ↔ none = some x; simp
  | coe z => change x ∈ ({z} : Finset C) ↔ some z = some x; simp [eq_comm]

theorem legal (h : Fits q x) : FairRun.route.Legal (val x) (fee j q) := by
  let S := insert x (visible q)
  have memS (y : C) (h : ∃ i, q i = ↑y) : y ∈ S := Finset.mem_insert_of_mem ((mem q y).mpr h)
  have pos : S.card - 1 + 1 = S.card := Nat.sub_add_cancel (Finset.card_pos.mpr ⟨x,Finset.mem_insert_self ..⟩)
  let e := S.orderIsoOfFin rfl
  let u (a : C) := if ha : a ∈ S then (e.symm ⟨a,ha⟩).val else 0
  let f (i : ℕ) := if hi : i < S.card then val (e ⟨i,hi⟩).val else val x
  have b : Bound q u (S.card - 1 + 1) := by
    rw [pos]
    intro i a ha
    simp only [u,dif_pos (show a ∈ S from memS a ⟨i,ha⟩)]
    exact Fin.isLt _
  have a := certified j b h.1 (by
    intro i d y z hy hz l
    rw [show u y = _ from dif_pos (show y ∈ S from memS y ⟨i,hy⟩),
        show u z = _ from dif_pos (show z ∈ S from memS z ⟨d,hz⟩)]
    exact e.symm.strictMono l)
  let p : Price := ⟨_,_,a⟩
  have hi : Price.mark < p := by
    exact (show R5KLowerGap.mark < rungKey 0 by decide +kernel).trans_le
      ((rung_inc.monotone (Nat.zero_le _)).trans (wide _ _ _))
  have eq : fee j q = roll f p := by
    funext v
    apply Eq.symm
    apply expected j b v (v ∘ f)
    intro i y hy
    have t : y ∈ S := memS y ⟨i,hy⟩
    simp [f,u,t]
  rw [eq]
  refine legal_roll f a hi ?_ ?_
  · intro i d l t
    rw [pos] at t
    rw [show f i = _ from dif_pos (l.trans t),show f d = _ from dif_pos t]
    exact e.strictMono l
  intro i l
  rw [pos] at l
  rw [show f i = _ from dif_pos l]
  rcases Finset.mem_insert.mp (e ⟨i,l⟩).property with eq|m
  · rw [eq]
  obtain ⟨d,w⟩ := (mem q _).mp m
  exact h.2 d _ w

theorem floor (j : ℕ) (q : Tag K) (v : X → ℕ) : rungKey (K+2*j) ≤ fee j q v :=
  wide _ _ _

theorem roof (j : ℕ) (q : Tag K) (v : X → ℕ) : fee j q v < rungKey (K+2*j+2) :=
  narrow _ _ _ (small ((ok q (v ∘ val)).up (Nat.le_succ _)))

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
  simp only [act,fee,bill,l,e]

theorem cheaper (l : OmegaY.PTO.Earlier j t i q) : FairRun.route.Cheaper (fee j t) (fee i q) := by
  rcases l with l|⟨rfl,d,a,h⟩
  · exact ⟨0,fun _ _ => (roof j t _).trans_le ((rung_inc.monotone
      (show K+2*j+2 ≤ K+2*i by omega)).trans (floor i q _))⟩
  let S := visible t ∪ visible q
  refine ⟨S.sup (fun x => (val x).born),fun n hn => ?_⟩
  let v (x : C) := FairRun.route.pos (val x) n
  let k := limit t v + limit q v
  have left : limit t v ≤ k := Nat.le_add_right ..
  have right : limit q v ≤ k := Nat.le_add_left ..
  change bill t j (limit t v) v < bill q j (limit q v) v
  rw [bill_same j ((ok t v).up (Nat.le_succ _)) left,bill_same j ((ok q v).up (Nat.le_succ _)) right]
  apply lex _ _ _ (by simp [values])
  apply ofFnLex _ _ d (fun i l => congrArg (digitOf (k+1) v) (a i l))
  apply digit_lt h (((ok t v).up (left.trans (Nat.le_succ _))) d)
  intro x y tx qy l
  have born (z) (m : z ∈ S) : (val z).born ≤ n :=
    (Finset.le_sup (f:=fun z => (val z).born) m).trans hn
  exact (lt_at (born x (Finset.mem_union_left _ ((mem _ _).mpr ⟨d,tx⟩)))
    (born y (Finset.mem_union_right _ ((mem _ _).mpr ⟨d,qy⟩)))).mp l

open Ordinal
abbrev Rel {K : ℕ} (r j : ℕ) (q : Tag K) (x y : C) :=
  j < r ∧ Fits q x ∧ FairRun.route.Edge (val x) (val y) (fee j q)

set_option maxHeartbeats 600000 in
def make (K r : ℕ) (p E : C) (h : FairRun.route.Edge (val p) (val E) (fun _ => R5KLowerGap.J 0)) :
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
    exact (roof j (high K C) _).trans (cap _)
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

/-- 同一条 J₀ 真边同时承载全部有限参数。 -/
theorem common (o : OrderD) {x y : D} (h : graph.edge (R5KLowerGap.J 0) x.val y.val) :
    omegaType ≤ @typein D (· < ·) o x ∧ omega0 ^ (@typein D (· < ·) o x) = @typein D (· < ·) o x := by
  letI := o
  letI : Countable X := Function.Injective.countable (f:=fun x : X => (x.born,x.original))
    (fun _ _ l => Route.Name.ext (Prod.mk.inj l).1 (Prod.mk.inj l).2)
  refine ⟨omegaType_le_scales.trans ?_,(make 1 1 x y h).fixed⟩
  apply Ordinal.iSup_le
  intro K
  apply (scale_lub K).2
  rintro _ ⟨r,rfl⟩
  exact (make K (r+2) x y h).smaller.le
#print axioms common
end R5KBandsAudit
