import R5KBandsIterateFee
/-! 同一次改放允许混合键长、带号以及旧登记。 -/
set_option autoImplicit false
noncomputable section
namespace R5KBandsIterate
open R5KLowerRestart R5KLowerRestart.FairRun OmegaY.PTO OmegaY.Keys R5KFullRoute Ordinal
open R5KPriceRanks.Moving (C val Tag)
open scoped Classical

abbrev Rel {K : ℕ} (r j : ℕ) (q : Tag K) (x y : C) :=
  j < r ∧ Fits q x ∧ FairRun.route.Edge (val x) (val y) (fee j q)

abbrev Pay (n r : ℕ) (I : Type) (K : I → ℕ) := Σ i, Fin r × Template (K i) n × Fin n

theorem together {n : ℕ} (u : Fin n → C) (c : Fin n) {y : C} {β : Route.Cost X}
    (mono : StrictMono u) (bd : ∀ a, u a < y) (ctrl : FairRun.route.Edge (val (u c)) (val y) β)
    {I : Type} [Fintype I] (K : I → ℕ) (r : ℕ)
    (old : List X) (lt : ∀ a ∈ old, a < val y)
    (prior : List FairRun.route.Triple) (inside : ∀ e ∈ prior,
      FairRun.route.Edge e.1 e.2.1 e.2.2 ∧ e.2.1 < val y)
    (ends : List FairRun.route.Pair) (cover : ∀ e ∈ ends,
      FairRun.route.Edge e.1 (val y) e.2 ∧ FairRun.route.Cheaper e.2 β) :
    ∃ (v : Fin n → C) (g : X → X), StrictMono v ∧ (∀ a, v a < u c) ∧
      (∀ a, a < c → v a = u a) ∧ (∀ a, val (v a) = g (val (u a))) ∧
      FairRun.route.Reflected (val (u c)) (val y) old prior ends g ∧
      (∀ i j (s : Template (K i) n) a b, Rel r j (eval s u) (u a) (u b) →
        Rel r j (eval s v) (v a) (v b)) ∧
      (∀ i j (s : Template (K i) n) a, FairRun.route.Cheaper (fee j (eval s u)) β →
        Rel r j (eval s u) (u a) y → Rel r j (eval s v) (v a) (u c)) := by
  let L := (Finset.univ : Finset (Fin n)).toList.map (fun a => val (u a))
  let req (w : Pay n r I K) := (val (u w.2.2.2),fee w.2.1 (eval w.2.2.1 u))
  let atom (w : Pay n r I K × Fin n) := ((req w.1).1,val (u w.2),(req w.1).2)
  let A := (Finset.univ.image atom).filter fun w => FairRun.route.Edge w.1 w.2.1 w.2.2
  let B := (Finset.univ.image req).filter fun w =>
    FairRun.route.Edge w.1 (val y) w.2 ∧ FairRun.route.Cheaper w.2 β
  have mem (a) : val (u a) ∈ L ++ old := List.mem_append_left _ (List.mem_map.mpr ⟨a,by simp,rfl⟩)
  have points : ∀ x ∈ L ++ old, x < val y := by
    intro x m; rcases List.mem_append.mp m with h|h
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp h; exact bd a
    exact lt _ h
  have int : ∀ e ∈ A.toList ++ prior, FairRun.route.Edge e.1 e.2.1 e.2.2 ∧ e.2.1 < val y := by
    intro e h; rcases List.mem_append.mp h with h|h
    · obtain ⟨a,t⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp h)
      obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp a; exact ⟨t,bd _⟩
    exact inside _ h
  have last : ∀ e ∈ B.toList ++ ends, FairRun.route.Edge e.1 (val y) e.2 ∧
      FairRun.route.Cheaper e.2 β := by
    intro e h; rcases List.mem_append.mp h with h|h
    · exact (Finset.mem_filter.mp (Finset.mem_toList.mp h)).2
    exact cover _ h
  obtain ⟨g,z⟩ := Route.batch fair ctrl _ points _ int _ last
  have low (a) := z.below _ (mem a)
  let v (a) : C := ⟨⟨g (val (u a)),(low a).trans (u c).val.property⟩,
    lt_trans (show (⟨g (val (u a)),_⟩ : D) < (u c).val from low a) (u c).property⟩
  have vm : StrictMono v := fun a b l => z.mono _ (mem a) _ (mem b) (mono l)
  refine ⟨v,g,vm,low,fun a l => Subtype.ext (Subtype.ext (z.fixed _ (mem a) (mono l))),
    fun _ => rfl,?_,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · exact fun _ a _ b => z.mono _ (List.mem_append_right _ a) _ (List.mem_append_right _ b)
    · exact fun _ a => z.below _ (List.mem_append_right _ a)
    · exact fun _ a => z.fixed _ (List.mem_append_right _ a)
    · exact fun _ a => z.left _ (List.mem_append_right _ a)
    · exact fun _ a => z.edges _ (List.mem_append_right _ a)
    · exact fun _ a => z.terminal _ (List.mem_append_right _ a)
  · rintro i j s a b ⟨jr,m,e⟩
    refine ⟨jr,fits_move mono vm m,?_⟩
    let w : Pay n r I K := ⟨i,⟨j,jr⟩,s,a⟩
    have tr := z.edges (atom (w,b)) (List.mem_append_left _ (Finset.mem_toList.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem atom (Finset.mem_univ _),e⟩)))
    change FairRun.route.Edge (val (v a)) (val (v b)) (Route.act g (fee j (eval s u))) at tr
    rwa [natural u v g (fun _ => rfl)] at tr
  rintro i j s a l ⟨jr,m,e⟩
  refine ⟨jr,fits_move mono vm m,?_⟩
  let w : Pay n r I K := ⟨i,⟨j,jr⟩,s,a⟩
  have tr := z.terminal (req w) (List.mem_append_left _ (Finset.mem_toList.mpr
    (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem req (Finset.mem_univ _),e,l⟩)))
  change FairRun.route.Edge (val (v a)) (val (u c)) (Route.act g (fee j (eval s u))) at tr
  rwa [natural u v g (fun _ => rfl)] at tr

abbrev Strong (p E : C) := FairRun.route.Edge (val p) (val E) (fun _ => R5KLowerGap.J 1)
def make (K r : ℕ) (p E : C) (h : Strong p E) :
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
    exact roof j (high K C) _
  reflect := by
    rintro n u c i q y mono bd ⟨_,_,ctrl⟩
    obtain ⟨v,_,m,b,f,_,_,h,t⟩ := together u c mono bd ctrl (fun _ : Unit => K) r
      [] (by simp) [] (by simp) [] (by simp)
    exact ⟨v,m,b,f,h (),fun j s a l => t () j s a (cheaper l)⟩
end R5KBandsIterate
