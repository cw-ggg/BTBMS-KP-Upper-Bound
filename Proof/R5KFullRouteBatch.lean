import R5KFullRouteStep
set_option autoImplicit false
noncomputable section
namespace R5KFullRoute
open R5KLowerRestart R5KLowerRestart.Route Price
variable {P : Route} {G H : Stage} {z : ℕ → P.Name}

theorem advance (fair : P.Fair) (fin : FiniteGraph G) (d : Model G z) (r : Turn G H) :
    ∃ w : ℕ → P.Name, Model H w ∧ ∀ i, w (r.old i) = z i := by
  classical
  let S := (List.range r.u).map z
  have mem (i) (h : i < r.u) : z i ∈ S := List.mem_map.mpr ⟨i,List.mem_range.mpr h,rfl⟩
  have below : ∀ a ∈ S, a < z r.u := by
    intro a h
    obtain ⟨i,t,rfl⟩ := List.mem_map.mp h
    exact d.inc _ _ (List.mem_range.mp t) r.bound
  have reg_iff (v : ℕ × ℕ × Price) : v ∈ fin.toFinset ↔ G.reg v.1 v.2.1 v.2.2 :=
    Set.Finite.mem_toFinset fin
  let T := fin.toFinset.toList.filter fun v => v.2.1 < r.u ∧ mark < v.2.2
  let L := T.map fun v => (z v.1,z v.2.1,roll z v.2.2)
  let D := r.requests.map fun v => (z v.1,roll z v.2)
  have inside : ∀ e ∈ L, P.Edge e.1 e.2.1 e.2.2 ∧ e.2.1 < z r.u := by
    intro e h
    obtain ⟨v,vh,rfl⟩ := List.mem_map.mp h
    have k : G.reg v.1 v.2.1 v.2.2 ∧ v.2.1 < r.u ∧ mark < v.2.2 := by
      simpa [T,reg_iff] using vh
    exact ⟨d.edge k.1 k.2.2,d.inc _ _ k.2.1 r.bound⟩
  have terminal : ∀ e ∈ D, P.Edge e.1 (z r.u) e.2 ∧ P.Cheaper e.2 (roll z r.β) := by
    intro e h
    obtain ⟨v,vh,rfl⟩ := List.mem_map.mp h
    obtain ⟨a,b⟩ := r.legal _ vh
    exact ⟨d.paid fair a,cost_lt d.inc (a.1.mono (a.bounds.1.trans r.bound))
      (r.control.1.mono (r.lt.trans r.bound)) b⟩
  obtain ⟨f,b⟩ := batch fair (d.paid fair r.control) S below L inside D terminal
  obtain ⟨w,m,old,left⟩ := splice r d.inc f
    (fun i j l h => b.mono _ (mem _ (l.trans h)) _ (mem _ h) (d.inc _ _ l (r.below h)))
    (fun i h => b.below _ (mem _ h)) (fun i h => b.fixed _ (mem _ (h.trans r.lt))
      (d.inc _ _ h (r.lt.trans r.bound)))
  refine ⟨w,⟨m,?_⟩,old⟩
  intro i j q reg high
  obtain ⟨ij,bj,fit⟩ := H.valid reg
  have pre {a p} (e : FitsAt (a+1) p) (l : a < r.u) : roll w p = act f (roll z p) :=
    agree (w := f ∘ z) e fun k hk => left k (hk.trans_le l)
  rcases r.source reg with ⟨x,y,p,o,rfl,rfl,l⟩|⟨p,o,l,h⟩|⟨p,o,rfl,h⟩
  · change q ≤ tag r.job.old p at l
    have a : mark < tag r.job.old p := high.trans_le l
    have t : mark < p := (tag_lt r.job.old).lt_iff_lt.mp (by rwa [tag_mark])
    refine lower fair m bj fit high (site_fits r.job.old (G.valid o).2.2) l ?_ ij
    have eq : roll w (tag r.job.old p) = roll z p := by
      funext u
      exact (twice r.job.old (u ∘ w) p.key).trans (congrArg (fun g => rename g p.key)
        (funext fun i => congrArg u (old i)))
    unfold Turn.old at old; rw [eq,old,old]; exact d.edge o t
  · have u := (G.valid o).2.2
    refine lower fair m bj fit high u h ?_ ij
    have a : (i,j,p) ∈ T := by simpa [T,reg_iff] using And.intro o (And.intro l (high.trans_le h))
    rw [pre u (ij.trans l),left i (ij.trans l),left j l]
    exact b.edges (z i,z j,roll z p) (List.mem_map.mpr ⟨_,a,rfl⟩)
  · have u : FitsAt (i+1) p := (r.legal _ o).1.1
    refine lower fair m bj fit high u h ?_ ij
    have atU : w r.u = z r.c := r.at_cut ▸ old r.c
    rw [pre u ij,left i ij,atU]
    exact b.terminal (z i,roll z p) (List.mem_map.mpr ⟨_,o,rfl⟩)

#print axioms advance
end R5KFullRoute
