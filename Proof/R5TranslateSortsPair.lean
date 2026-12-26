import R5AdmissibleDomainTheory

/-! 两个不同的内部标签即可编码同一个实数良序。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5TranslateSorts
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open OmegaY.PTO.Gap.SetTree (Term pair_inj)
open GapStudy.GapNext.Weak.Syntax (ex ex_eval alt alt_eval packed_eval)
open GapStudy.GapNext.Strong.Syntax (pair)
open GapStudy.RealClock.Syntax (edge clock order minimum)
noncomputable section
variable {M : Model} (B : Ground M) (a b : M.N)

def bits (x y : M.R) (k : M.N) :=
  (∃ i, B.pack a i = k ∧ M.lower i x) ∨ (∃ i, B.pack b i = k ∧ M.lower i y)

theorem bits_def {X : Type} {Γ : Ctx M X} {x y : X → M.R} {n : X → M.N}
    (p : Term Γ.real x) (q : Term Γ.real y) (t : Term Γ.num n) :
    Simple Γ (fun w => bits B a b (x w) (y w) (n w)) := by
  apply Simple.or
  · refine Local.exN ?_
    intro Y Δ π m i h
    exact (B.pack_def (Term.const _) h (m.num t)).and (Simple.mem h (m.real p))
  refine Local.exN ?_
  intro Y Δ π m i h
  exact (B.pack_def (Term.const _) h (m.num t)).and (Simple.mem h (m.real q))

def join (x y : M.R) := (Simple.realizeN B.low
  (bits_def B a b (Term.const x) (Term.const y) (numId M))).choose

theorem read_join (x y : M.R) (k : M.N) : M.lower k (join B a b x y) ↔ bits B a b x y k :=
  (Simple.realizeN B.low (bits_def B a b (Term.const x) (Term.const y) (numId M))).choose_spec k

theorem join_def {X : Type} {Γ : Ctx M X} {x y z : X → M.R}
    (p : Term Γ.real x) (q : Term Γ.real y) (t : Term Γ.real z) :
    Simple Γ (fun w => join B a b (x w) (y w) = z w) := by
  refine (Local.allN (R:=fun w i => bits B a b (x w) (y w) i ↔ M.lower i (z w)) ?_).congr ?_
  · intro Y Δ π m i h
    exact (bits_def B a b (m.real p) (m.real q) h).iff (Simple.mem h (m.real t))
  intro w
  exact ⟨fun e => M.real_ext fun i => (read_join _ _ _ _ _ i).trans (e i),
    fun e i => by rw [←e]; exact (read_join _ _ _ _ _ i).symm⟩

theorem join_inj (ne : a ≠ b) {x y z w : M.R} (e : join B a b x y = join B a b z w) :
    x = z ∧ y = w := by
  have l (r s : M.R) (i : M.N) : M.lower (B.pack a i) (join B a b r s) ↔ M.lower i r := by
    rw [read_join]
    constructor
    · rintro (⟨_,h,t⟩|⟨_,h,_⟩)
      · exact (pair_inj B.ar h).2 ▸ t
      exact (ne (pair_inj B.ar h).1.symm).elim
    exact fun t => .inl ⟨i,rfl,t⟩
  have r (u v : M.R) (i : M.N) : M.lower (B.pack b i) (join B a b u v) ↔ M.lower i v := by
    rw [read_join]
    constructor
    · rintro (⟨_,h,_⟩|⟨_,h,t⟩)
      · exact (ne (pair_inj B.ar h).1).elim
      exact (pair_inj B.ar h).2 ▸ t
    exact fun t => .inr ⟨i,rfl,t⟩
  exact ⟨M.real_ext fun i => by rw [←l x y,←l z w,e],M.real_ext fun i => by rw [←r x y,←r z w,e]⟩

theorem recode (ne : a ≠ b) (W : M.F) :
    ∃ E, ∀ x y, M.upper (join B a b x y) E ↔ B.edge W x y := by
  have d : Simple (realCtx M) (fun z => ∃ x y, join B a b x y = z ∧ B.edge W x y) := by
    refine Local.exR ?_
    intro X Γ π m x p
    refine Local.exR ?_
    intro Y Δ τ l y q
    exact (join_def B a b (l.real p) q ((m.trans l).real (realId M))).and
      (B.edge_def (Term.const W) (l.real p) q)
  obtain ⟨E,h⟩ := d.realizeR B.low
  refine ⟨E,fun x y => (h _).trans ?_⟩
  constructor
  · rintro ⟨u,v,e,t⟩
    obtain ⟨rfl,rfl⟩ := join_inj B a b ne e
    exact t
  exact fun t => ⟨x,y,rfl,t⟩

theorem pair_eval (i j z : ℕ) (ρ : Env M) :
    (pair i j z).eval ρ ↔ join B (ρ.n 0) (ρ.n 1) (ρ.r i) (ρ.r j) = ρ.r z := by
  simp only [pair,Low.eval,Low.iff_eval,alt_eval,ex_eval,packed_eval B,Env.bind,cons]
  exact ⟨fun h => M.real_ext fun k => (read_join B _ _ _ _ k).trans (h k).symm,
    fun e k => by rw [←e]; exact read_join B _ _ _ _ _⟩

theorem edge_eval (e i j : ℕ) (ρ : Env M) : (edge e i j).eval ρ ↔
    M.upper (join B (ρ.n 0) (ρ.n 1) (ρ.r i) (ρ.r j)) (ρ.f e) := by
  rw [edge,ex_eval]
  refine Iff.trans (b:=∃z, join B (ρ.n 0) (ρ.n 1) (ρ.r i) (ρ.r j)=z ∧ M.upper z (ρ.f e))
    (exists_congr fun z => and_congr (pair_eval B _ _ _ (ρ.bind .real z)) Iff.rfl) ?_
  exact ⟨by rintro ⟨_,rfl,t⟩;exact t,fun t => ⟨_,rfl,t⟩⟩

def conclusion : Full := .exF (.exF (.and (.low (.all .real (.elem 0 0))) clock))

theorem order_at (w : R5AdmissibleDomain.HasW B) (ρ : Env M) (ne : ρ.n 0 ≠ ρ.n 1) :
    conclusion.eval ρ := by
  obtain ⟨W,I,full,t⟩ := w
  obtain ⟨E,e⟩ := recode B _ _ ne W
  rw [conclusion,Full.exF_eval]
  refine ⟨E,(Full.exF_eval _ _).mpr ⟨I,full,?_⟩⟩
  simp only [clock,order,minimum,Full.eval,Low.eval,Low.imp_eval,Low.realEq_eval,ex_eval,
    alt_eval,edge_eval B,Env.bind,cons,Env.top,Model.Val,e]
  exact ⟨⟨t.1,t.2.1,t.2.2.1⟩,t.2.2.2⟩

end
end R5TranslateSorts
