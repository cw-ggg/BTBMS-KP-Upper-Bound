import OrdinalBridge.Refresh.BoundsNext

/-! 在同一条边上保留第零带全顶，第一带以低于切点的任意秩作键首。 -/
set_option autoImplicit false
namespace OmegaExit
open OmegaY.PTO OmegaY.Keys Ordinal OrdinalBridge
open scoped Ordinal
noncomputable section
variable {X : Type} [LinearOrder X] {W : Bands 2 2 X} {x y t b : X} {q : Key 2 X}

structure Guard (W : Bands 2 2 X) (x y : X) (q : Key 2 X) : Prop where
  low : W.R 0 (high 2 X) x y
  pay : W.R 1 q x y

theorem Guard.start (W : Bands 2 2 X) : Guard W W.p W.E (high 2 X) :=
  ⟨W.initial 0 (by decide),W.initial 1 (by decide)⟩

theorem Guard.reflect (s : Guard W x y q) {n : ℕ} (f : Fin n → X) (i j : Fin n)
    (fs : StrictMono f) (last : ∀ a, a ≤ i) (e : f i = x) (lt : axis 1 (f j) < q) :
    ∃ z, (∀ a, a < i → f a < z) ∧ z < x ∧ Guard W z x (axis 1 (if j=i then z else f j)) := by
  have h : W.R 1 q (f i) y := e.symm ▸ s.pay
  have l (a) : f a < y := (fs.monotone (last a)).trans_lt (W.valid h).2.2
  obtain ⟨g,m,d,fix,_,ends⟩ := W.reflect f i fs l h
  have p := ends 1 (axisTerm 1 j) i
  rw [axis_eq,axis_eq,e] at p
  have a := p (.inr ⟨rfl,lt⟩) (W.weaken s.pay ((axis_fits ..).mpr
    ((fs.monotone (last j)).trans_eq e)) lt.le)
  have u : g j = if j=i then g i else f j := by
    split
    · rename_i eq;rw [eq]
    · rename_i ne;exact fix j (lt_of_le_of_ne (last j) ne)
  rw [u] at a
  have r := ends 0 (fun _ => none) i (.inl (by decide)) (show W.R 0 (high 2 X) (f i) y by rw [e];exact s.low)
  rw [e] at r
  exact ⟨g i,fun a v => (fix a v).symm.trans_lt (m v),(d i).trans_eq e,r,a⟩

theorem Guard.self (s : Guard W x y (high 2 X)) (l : b < x) :
    ∃ z, b < z ∧ z < x ∧ Guard W z x (axis 1 z) := by
  let f : Fin 2 → X := ![b,x]
  have fs : StrictMono f := Fin.strictMono_iff_lt_succ.mpr (by intro i;fin_cases i;exact l)
  have hi : axis 1 x < high 2 X := ⟨0,fun i h => (Fin.not_lt_zero i h).elim,by simp [axis,headKey,high]⟩
  obtain ⟨z,d,h,u⟩ := s.reflect f 1 1 fs (fun i => Fin.le_last i) rfl hi
  exact ⟨z,d 0 (by decide),h,u⟩

theorem Guard.lower (s : Guard W x y q) (l : b < x) (tx : t < x) (h : axis 1 t < q) :
    ∃ z, b < z ∧ t < z ∧ z < x ∧ Guard W z x (axis 1 t) := by
  rcases lt_or_ge t b with a|a
  · let f : Fin 3 → X := ![t,b,x]
    have fs : StrictMono f := Fin.strictMono_iff_lt_succ.mpr (by intro i;fin_cases i;exact a;exact l)
    obtain ⟨z,d,m,u⟩ := s.reflect f 2 0 fs (fun i => Fin.le_last i) rfl h
    exact ⟨z,d 1 (by decide),d 0 (by decide),m,u⟩
  let f : Fin 2 → X := ![t,x]
  have fs : StrictMono f := Fin.strictMono_iff_lt_succ.mpr (by intro i;fin_cases i;exact tx)
  obtain ⟨z,d,m,u⟩ := s.reflect f 1 0 fs (fun i => Fin.le_last i) rfl h
  exact ⟨z,a.trans_lt (d 0 (by decide)),d 0 (by decide),m,u⟩

def bottom (W : Bands 2 2 X) : Bands 2 1 X where
  R i p a b := i < 1 ∧ W.R i p a b
  p := W.p
  E := W.E
  lt := W.lt
  valid := fun e => ⟨e.1,(W.valid e.2).2⟩
  weaken := fun e f g => ⟨e.1,W.weaken e.2 f g⟩
  initial := fun i l => ⟨l,W.initial i (by omega)⟩
  reflect := by
    intro n f i j p a fs l e
    obtain ⟨g,m,d,v,k,t⟩ := W.reflect f i fs l e.2
    exact ⟨g,m,d,v,fun _ _ _ _ h => ⟨h.1,k _ _ _ _ h.2⟩,fun _ _ _ r h => ⟨h.1,t _ _ _ r h.2⟩⟩

variable [WellFoundedLT X] [Countable X]
local notation "rk" => typein ((· < ·) : X → X → Prop)

theorem Guard.closed (s : Guard W x y q) : LocalStatic.Closed (rk x) := by
  have p : (bottom W).R 0 (axis 1 x) x y :=
    ⟨by decide,W.weaken s.low ((axis_fits ..).mpr le_rfl) (le_high _)⟩
  exact LocalStatic.diagonal p (by simp [axis,headKey])

omit [Countable X] in
theorem Guard.price (s : Guard W x y q) {a : Ordinal.{0}} (l : a < rk x) (tx : t < x)
    (h : axis 1 t < q) : ∃ z, a < rk z ∧ t < z ∧ z < x ∧ Guard W z x (axis 1 t) := by
  obtain ⟨b,e⟩ := typein_surj _ (l.trans (typein_lt_type _ _))
  obtain ⟨z,u,v,d,g⟩ := s.lower ((typein_lt_typein _).mp (e.trans_lt l)) tx h
  exact ⟨z,e.symm.trans_lt ((typein_lt_typein _).mpr u),v,d,g⟩

#print axioms Guard.reflect
#print axioms Guard.self
#print axioms Guard.lower
#print axioms Guard.closed
#print axioms Guard.price
end
end OmegaExit
