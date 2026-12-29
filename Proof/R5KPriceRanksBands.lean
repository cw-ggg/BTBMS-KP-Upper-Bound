import R5KPriceRanksMoving
set_option autoImplicit false
noncomputable section
namespace R5KPriceRanks.Moving
open R5KLowerRestart R5KLowerRestart.FairRun OmegaY.PTO OmegaY.Keys R5KFullRoute Ordinal
open scoped Classical

abbrev Rel {K : ℕ} (r j : ℕ) (q : Tag K) (x y : C) :=
  j < r ∧ Fits q x ∧ FairRun.route.Edge (val x) (val y) (fee j q)

set_option maxHeartbeats 600000 in
def make (K r : ℕ) (p E : C) (h : FairRun.route.Edge (val p) (val E) (fun _ => R5KLowerGap.J (K+2*r))) :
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
    exact (roof j (high K C) _).trans_le (R5KLowerGap.prices.monotone (by omega))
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
    let v (a) : C := ⟨⟨g (val (u a)),(low a).trans (u c).val.property⟩,
      lt_trans (show (⟨g (val (u a)),_⟩ : D) < (u c).val from low a) (u c).property⟩
    have vm : StrictMono v := fun a b l => z.mono _ (mem a) _ (mem b) (mono l)
    refine ⟨v,vm,low,fun a l => Subtype.ext (Subtype.ext (z.fixed _ (mem a) (mono l))),?_,?_⟩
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

theorem allBands (K r : ℕ) : Nonempty (Bands K r C) := by
  obtain ⟨p,v,l,k,e⟩ := graph.pair (K+2*r)
  exact ⟨make K r ⟨p,l.trans k⟩ ⟨v,k⟩ e⟩

theorem below (o : OrderD) : OmegaY.PTO.omegaType ≤ @typein D (· < ·) o graph.a := by
  letI := o
  letI : Countable X := Function.Injective.countable (f:=fun x : X => (x.born,x.original))
    (fun _ _ l => Route.Name.ext (Prod.mk.inj l).1 (Prod.mk.inj l).2)
  apply omegaType_le_scales.trans
  apply Ordinal.iSup_le
  intro K
  apply (scale_lub K).2
  rintro _ ⟨r,rfl⟩
  obtain ⟨W⟩ := allBands K (r+1)
  exact W.minimal.trans_eq (type_subrel ((· < ·) : D → D → Prop) graph.a)

theorem highMass (o : OrderD) : OmegaY.PTO.omegaType < mass o := by
  letI := o
  exact (below o).trans_lt (typein_lt_type _ graph.a)

#print axioms allBands
#print axioms highMass
end R5KPriceRanks.Moving
