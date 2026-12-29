import OrdinalBridge.OmegaExit.Margin2

/-! 固定第一个坐标，第二个坐标仍可以沿任意装饰的实际秩反射。 -/
set_option autoImplicit false
namespace OmegaExit
open OmegaY.PTO OmegaY.Keys Ordinal OrdinalBridge
open scoped Ordinal
noncomputable section
variable {X : Type} [LinearOrder X] {W : Bands 2 2 X} {x y t u b : X} {q : Key 2 X}

def pair (t u : X) : Key 2 X := toLex ![↑t,↑u]

theorem pair_fits (l : t ≤ u) (d : u < x) : Fits (pair t u) x := by
  constructor
  · intro i j e
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact WithTop.coe_le_coe.mpr l
    · exact (by decide : ¬(1 : Fin 2) ≤ 0) e |>.elim
    · exact le_rfl
  · intro i z h
    fin_cases i
    · exact (WithTop.coe_eq_coe.mp (show (↑t : WithTop X) = ↑z from h)) ▸ l.trans d.le
    exact (WithTop.coe_eq_coe.mp (show (↑u : WithTop X) = ↑z from h)) ▸ d.le

theorem pair_mono (t : X) (l : u < b) : pair t u < pair t b := by
  refine ⟨1,?_,WithTop.coe_lt_coe.mpr l⟩
  intro i h
  fin_cases i
  · rfl
  exact (lt_irrefl (1 : Fin 2) h).elim

theorem pair_axis (t u : X) : pair t u < axis 1 t := by
  refine ⟨1,?_,WithTop.coe_lt_top u⟩
  intro i h
  fin_cases i
  · rfl
  exact (lt_irrefl (1 : Fin 2) h).elim

theorem Guard.freeze (s : Guard W x y q) (l : b < x) (tu : t ≤ u) (ux : u < x) (h : pair t u < q) :
    ∃ z, b < z ∧ u < z ∧ z < x ∧ Guard W z x (pair t u) := by
  let F : Finset X := {t,u,b,x}
  let f := F.orderEmbOfFin rfl
  have hit (v : X) (hv : v ∈ F) : ∃ j, f j = v := by
    change v ∈ Set.range f
    rwa [Finset.range_orderEmbOfFin]
  obtain ⟨i,ei⟩ := hit t (by simp [F])
  obtain ⟨j,ej⟩ := hit u (by simp [F])
  obtain ⟨a,ea⟩ := hit b (by simp [F])
  obtain ⟨c,ec⟩ := hit x (by simp [F])
  have bd (k) : f k < y := by
    have m : f k ∈ F := F.orderEmbOfFin_mem rfl k
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    apply lt_of_le_of_lt _ (W.valid s.low).2.2
    rcases m with e|e|e|e <;> rw [e]
    · exact tu.trans ux.le
    · exact ux.le
    · exact l.le
  obtain ⟨g,m,d,fix,_,ends⟩ := W.reflect f c f.strictMono bd (show W.R 1 q (f c) y by rw [ec];exact s.pay)
  have read (v : Fin F.card → X) : eval ![some i,some j] v = pair (v i) (v j) := by
    funext k;fin_cases k <;> rfl
  have ic := f.lt_iff_lt.mp (ei.trans_lt ((tu.trans_lt ux).trans_eq ec.symm))
  have jc := f.lt_iff_lt.mp (ej.trans_lt (ux.trans_eq ec.symm))
  have ac := f.lt_iff_lt.mp (ea.trans_lt (l.trans_eq ec.symm))
  have p := ends 1 ![some i,some j] c
  rw [read,read,fix i ic,fix j jc,ei,ej,ec] at p
  have r := ends 0 (fun _ => none) c (.inl (by decide)) (show W.R 0 (high 2 X) (f c) y by rw [ec];exact s.low)
  rw [ec] at r
  exact ⟨g c,((fix _ ac).trans ea).symm.trans_lt (m ac),((fix _ jc).trans ej).symm.trans_lt (m jc),
    (d c).trans_eq ec,r,p (.inr ⟨rfl,h⟩) (W.weaken s.pay (pair_fits tu ux) h.le)⟩

#print axioms pair_fits
#print axioms pair_mono
#print axioms pair_axis
#print axioms Guard.freeze
end
end OmegaExit
