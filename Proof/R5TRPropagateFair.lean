import R5TRPropagateProjection
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5TRPropagate.Window
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local R5TRClock
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} (W : Window G)

def First (x a : M.R) := W.order.has a ∧ project G W.map a = x ∧
  ∀ b, W.order.has b → W.order.lt b a → ¬project G W.map b = x

theorem first (x : M.R) : ∃! a, W.First x a := by
  obtain ⟨D,d⟩ := unary_family G.low (P:=fun b => project G W.map b = x)
    (fun b => (projectLow G (Real.const _) (real b)).eq (Real.const _))
  obtain ⟨z,h,t⟩ := W.covers x
  obtain ⟨a,m,s,u⟩ := W.paid.wf D ⟨z,h,(d z).mpr t⟩
  refine ⟨a,⟨m,(d _).mp s,fun b q r e => u _ q r ((d _).mpr e)⟩,?_⟩
  rintro b ⟨q,r,e⟩
  rcases W.paid.order.tri _ _ q m with l|l|l
  · exact (u _ q l ((d _).mpr r)).elim
  · exact l
  exact (e _ m l ((d _).mp s)).elim

def rank (x : M.R) := (W.first x).choose

theorem atRank (x : M.R) : W.First x (W.rank x) := (W.first x).choose_spec.1

theorem rankLow {X : Type} {Γ : Ctx M X} {x : X → M.R} (a : Real Γ x) :
    Real Γ (fun w => W.rank (x w)) := by
  constructor
  intro _ Δ π r y b
  have d : Simple Δ (fun w => W.First (x (π w)) (y w)) := by
    refine (W.paid.low.has b).and (((projectLow G (Real.const _) (real b)).eq
      (a.comp r)).and (allR ?_))
    intro _ _ _ k _ u
    exact (W.paid.low.has u).imp ((W.paid.low.lt u (k.real b)).imp
      ((projectLow G (Real.const _) (real u)).eq (a.comp (r.trans k))).neg)
  exact d.congr fun w => ⟨fun h => (W.first _).unique (W.atRank _) h,
    fun e => e ▸ W.atRank _⟩

def signs : Axis M := ⟨fun x => x = x, fun x y => W.order.lt (W.rank x) (W.rank y)⟩

theorem well : Paid W.signs := by
  refine ⟨⟨fun a => Simple.eqR a a,fun a b => (W.rankLow (real a)).binary (W.rankLow (real b))
    W.paid.low.lt⟩,?_,?_⟩
  · refine ⟨fun x _ => W.paid.order.irrefl _ (W.atRank x).1,
      fun x y z _ _ _ => W.paid.order.trans _ _ _ (W.atRank x).1 (W.atRank y).1 (W.atRank z).1,?_⟩
    intro x y _ _
    rcases W.paid.order.tri _ _ (W.atRank x).1 (W.atRank y).1 with l|l|l
    · exact .inl l
    · exact .inr (.inl ((W.atRank x).2.1.symm.trans
        ((congrArg (project G W.map) l).trans (W.atRank y).2.1)))
    exact .inr (.inr l)
  rintro F ⟨x,_,t⟩
  obtain ⟨D,d⟩ := unary_family G.low (P:=fun a => ∃ y, M.upper y F ∧ W.rank y = a)
    (fun b => exR fun _ r _ u => (Simple.elem u (Term.const _)).and
      ((W.rankLow (real u)).eq (real (r.real b))))
  obtain ⟨r,_,q,h⟩ := W.paid.wf D ⟨_,(W.atRank x).1,(d _).mpr ⟨x,t,rfl⟩⟩
  obtain ⟨y,s,rfl⟩ := (d r).mp q
  exact ⟨y,rfl,s,fun z _ l g => h _ (W.atRank z).1 l ((d _).mpr ⟨z,g,rfl⟩)⟩

def Miss (x : M.R) (i : M.N) (y : M.R) :=
  ∀ z, ¬W.signs.lt x z → G.col (G.col z G.one) i ≠ y

theorem missing (x : M.R) (i : M.N) : ∃ y, W.Miss x i y := by
  obtain ⟨f,u⟩ := column G W.map G.one
  obtain ⟨g,v⟩ := column G f i
  obtain ⟨p,t⟩ := column G g G.zero
  have n := W.short _ (W.atRank x).1
  unfold onto at n
  have no := not_forall.mp (show ¬∀ y, ∃ z, W.order.lt z (W.rank x) ∧ project G p z = y
    from fun z => n ⟨p,z⟩)
  obtain ⟨y,h⟩ := no
  have diff : ∃ r, G.col (G.col x G.one) i ≠ G.pair y r := by
    by_contra! b
    exact G.ar.succ_ne _ (G.numeral_inj (G.pair_eq
      ((b (G.numeral G.one)).symm.trans (b (G.numeral G.zero)))).2)
  obtain ⟨r,e⟩ := diff
  refine ⟨G.pair y r,fun z l a => ?_⟩
  rcases W.well.order.tri _ _ (show W.signs.has x from rfl) (show W.signs.has z from rfl)
    with b|rfl|b
  · exact l b
  · exact e a
  exact h ⟨W.rank z,b,by
    rw [t,v,u,(W.atRank z).2.1,a]; exact M.real_ext fun k => (G.col_mem _ _ k).trans (G.left _ _ _)⟩

theorem missLow {X : Type} {Γ : Ctx M X} {x y : X → M.R} {i : X → M.N}
    (a : Real Γ x) (b : Local.Num Γ i) (c : Real Γ y) :
    Simple Γ (fun v => W.Miss (x v) (i v) (y v)) := by
  refine allR ?_
  intro _ _ _ m _ t
  exact ((a.comp m).binary (real t) W.well.low.lt).neg.imp
    ((G.col_def (G.col_def (real t) (Local.Num.const _)) (b.comp m)).eq (c.comp m)).neg

end
end R5TRPropagate.Window
