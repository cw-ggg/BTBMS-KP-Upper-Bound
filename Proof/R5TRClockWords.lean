import R5TRClockBase

/-! Finite weakly decreasing words represented by columns, padded with
an extra least letter. Every bound and position is internal to M. -/
set_option autoImplicit false
namespace R5TRClock.Words
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open OmegaY.PTO.Gap.SetTree (Term)
open OneY.PairPTO.ACA (lessIndex)
noncomputable section
variable {M : Model} (G : Ground M) (A : Axis M) (z : M.R)
    {X : Type} {Γ : Ctx M X} {u v : X → M.R} {i : X → M.N}

def has (w : M.R) := (∀ n, A.has (G.col w n)) ∧
  (∀ i j, M.pred lessIndex i j → ¬ A.lt (G.col w i) (G.col w j)) ∧
  ∃ n, G.col w n = z

def same (u v : M.R) (i : M.N) := ∀ j, M.pred lessIndex j i → G.col u j = G.col v j

def wins (u v : M.R) (i : M.N) := same G u v i ∧ A.lt (G.col u i) (G.col v i)

def axis : Axis M := ⟨has G A z,fun u v => ∃ i, wins G A u v i⟩

theorem sameLow (a : Real Γ u) (b : Real Γ v) (t : Local.Num Γ i) :
    Simple Γ (fun w => same G (u w) (v w) (i w)) := by
  refine allN ?_
  intro Y Δ π r j h
  exact ((num h).lt (t.comp r)).imp
    ((G.col_def (a.comp r) (num h)).eq (G.col_def (b.comp r) (num h)))

theorem winsLow (d : A.Defined) (a : Real Γ u) (b : Real Γ v) (t : Local.Num Γ i) :
    Simple Γ (fun w => wins G A (u w) (v w) (i w)) :=
  (sameLow G a b t).and ((G.col_def a t).binary (G.col_def b t) d.lt)

theorem defined (d : A.Defined) : (axis G A z).Defined := by
  constructor
  · intro X Γ w a
    refine Simple.and (allN ?_) (Simple.and (allN ?_) (exN ?_))
    · exact fun _ r _ b => (G.col_def (real (r.real a)) (num b)).unary d.has
    · intro Y Δ π r i b
      refine allN ?_
      intro Z Θ ρ k j c
      have s := real ((r.trans k).real a)
      exact ((num (k.num b)).lt (num c)).imp
        ((G.col_def s (num (k.num b))).binary (G.col_def s (num c)) d.lt).neg
    exact fun _ r _ b => (G.col_def (real (r.real a)) (num b)).eq (Real.const _)
  intro X Γ u v a b
  exact exN fun _ r _ t => winsLow G A d (real (r.real a)) (real (r.real b)) (num t)

theorem first {u v : M.R} (e : u ≠ v) :
    ∃ i, same G u v i ∧ G.col u i ≠ G.col v i := by
  have ex : ∃ i, G.col u i ≠ G.col v i := by
    by_contra! h
    apply e
    refine M.real_ext fun n => ?_
    have eq := congrArg (fun x => M.lower (G.ar.raw.right n) x) (h (G.ar.raw.left n))
    simpa only [G.col_mem,Ground.pack,G.ar.raw.pair_unpair] using Iff.of_eq eq
  obtain ⟨i,p,q⟩ := leastNumber G (P:=fun n => G.col u n ≠ G.col v n)
    ((G.col_def (Real.const u) (num (numId M))).eq
      (G.col_def (Real.const v) (num (numId M)))).neg ex
  exact ⟨i,fun j l => not_not.mp (q j l),p⟩

include G in
theorem triN (i j : M.N) : M.pred lessIndex i j ∨ i = j ∨ M.pred lessIndex j i := by
  by_cases l : M.pred lessIndex i j
  · exact .inl l
  by_cases r : M.pred lessIndex j i
  · exact .inr (.inr r)
  exact .inr (.inl (G.ar.linear.trichotomous _ _ l r))

theorem linear (h : Paid A) : Linear M (axis G A z).has (axis G A z).lt := by
  constructor
  · rintro u a ⟨i,_,p⟩
    exact h.order.irrefl _ (a.1 i) p
  · rintro u v w a b c ⟨i,s,p⟩ ⟨j,t,q⟩
    rcases triN G i j with l|rfl|l
    · exact ⟨i,fun k m => (s k m).trans (t k (G.ar.linear.trans _ _ _ m l)),by rwa [←t i l]⟩
    · exact ⟨i,fun k m => (s k m).trans (t k m),h.order.trans _ _ _ (a.1 i) (b.1 i) (c.1 i) p q⟩
    exact ⟨j,fun k m => (s k (G.ar.linear.trans _ _ _ m l)).trans (t k m),by rwa [s j l]⟩
  intro u v a b
  by_cases e : u = v
  · exact .inr (.inl e)
  obtain ⟨i,s,p⟩ := first G e
  rcases h.order.tri _ _ (a.1 i) (b.1 i) with l|l|l
  · exact .inl ⟨i,s,l⟩
  · exact (p l).elim
  exact .inr (.inr ⟨i,fun j m => (s j m).symm,l⟩)

variable (F : M.F)

def live (w : M.R) := has G A z w ∧ M.upper w F

theorem liveLow (d : A.Defined) : Unary (M:=M) (live G A z F) :=
  fun a => ((defined G A z d).has a).and (Simple.elem a (Term.const F))

variable (L : M.R → Prop)

def optimal (w : M.R) (n : M.N) := L w ∧
  ∀ u, L u → ∀ i, M.pred lessIndex i n → ¬wins G A u w i

theorem optimalLow (d : A.Defined) (low : Unary (M:=M) L) (a : Term Γ.real u) (b : Local.Num Γ i) :
    Simple Γ (fun w => optimal G A L (u w) (i w)) := by
  refine (low a).and (allR ?_)
  intro Y Δ π r v c
  refine (low c).imp (allN ?_)
  intro Z Θ ρ k j l
  exact ((num l).lt (b.comp (r.trans k))).imp
    (winsLow G A d (real (k.real c)) (real ((r.trans k).real a)) (num l)).neg

theorem beforeNext {i n : M.N} (l : M.pred lessIndex i (G.succ n)) :
    M.pred lessIndex i n ∨ i = n := by
  rcases triN G i n with p|p|p
  · exact .inl p
  · exact .inr p
  exact ((G.ar.succ n i).mpr p l).elim

theorem extend (h : Paid A) (low : Unary (M:=M) L)
    (sub : ∀ u, L u → ∀ i, A.has (G.col u i)) {n : M.N} {w : M.R} (b : optimal G A L w n) :
    ∃ v, optimal G A L v (G.succ n) := by
  let P (x : M.R) := ∃ u, L u ∧ same G u w n ∧ G.col u n = x
  have d : Unary (M:=M) P := by
    intro X Γ x a
    refine exR ?_
    intro Y Δ π m u t
    exact (low t).and
      ((sameLow G (real t) (Real.const w) (Local.Num.const n)).and
        ((G.col_def (real t) (Local.Num.const n)).eq (real (m.real a))))
  obtain ⟨Y,e⟩ := unary_family G.low d
  obtain ⟨x,_,k,r⟩ := h.wf Y ⟨_,sub _ b.1 n,(e _).mpr ⟨w,b.1,fun _ _ => rfl,rfl⟩⟩
  obtain ⟨v,t,s,rfl⟩ := (e x).mp k
  refine ⟨v,t,?_⟩
  rintro u a i l ⟨g,f⟩
  rcases beforeNext G l with p|rfl
  · exact b.2 _ a i p ⟨fun j q => (g j q).trans (s j (G.ar.linear.trans _ _ _ q p)),
      by rwa [←s i p]⟩
  exact r _ (sub _ a _) f ((e _).mpr ⟨u,a,fun j q => (g j q).trans (s j q),rfl⟩)

theorem optimalExists (h : Paid A) (low : Unary (M:=M) L)
    (sub : ∀ u, L u → ∀ i, A.has (G.col u i)) (a : ∃ w, L w) (n : M.N) :
    ∃ v, optimal G A L v n := by
  have d : Simple (numCtx M) (fun i => ∃ v, optimal G A L v i) :=
    exR fun _ k _ t => optimalLow G A L h.low low t (num (k.num (numId M)))
  obtain ⟨w,b⟩ := a
  exact G.induction d ⟨w,b,fun _ _ _ l => (G.ar.zero _ l).elim⟩
    (fun _ ⟨_,f⟩ => extend G A L h low sub f) n

abbrev best := optimal G A (live G A z F)

theorem bestExists (h : Paid A) (a : ∃ w, live G A z F w) (n : M.N) :
    ∃ v, best G A z F v n :=
  optimalExists G A _ h (liveLow G A z F h.low) (fun _ b => b.1.1) a n

def Active (x : M.R) := ∃ w i, best G A z F w (G.succ i) ∧ G.col w i = x

theorem activeLow (d : A.Defined) : Unary (M:=M) (Active G A z F) := by
  intro X Γ x a
  refine exR ?_
  intro Y Δ π m w b
  refine exN ?_
  intro Z Θ ρ r i c
  exact (optimalLow G A _ d (liveLow G A z F d) (r.real b) ((num c).next G)).and
    ((G.col_def (real (r.real b)) (num c)).eq (real ((m.trans r).real a)))

theorem initial {w : M.R} {i n : M.N} (b : best G A z F w n)
    (l : M.pred lessIndex i n) : Active G A z F (G.col w i) := by
  refine ⟨w,i,⟨b.1,fun u a j t => b.2 u a j ?_⟩,rfl⟩
  rcases beforeNext G t with p|rfl
  · exact G.ar.linear.trans _ _ _ p l
  exact l

theorem paid (h : Paid A) : Paid (axis G A z) := by
  refine ⟨defined G A z h.low,linear G A z h,?_⟩
  intro D e
  have a : ∃ w, live G A z D w := e
  obtain ⟨Y,t⟩ := unary_family G.low (activeLow G A z D h.low)
  obtain ⟨u,b⟩ := bestExists G A z D h a G.one
  obtain ⟨x,_,r,m⟩ := h.wf Y ⟨_,b.1.1.1 G.zero,(t _).mpr ⟨u,G.zero,b,rfl⟩⟩
  obtain ⟨w,i,k,rfl⟩ := (t x).mp r
  refine ⟨w,k.1.1,k.1.2,?_⟩
  rintro y q ⟨j,s,l⟩ dy
  obtain ⟨v,c⟩ := bestExists G A z D h a (G.succ j)
  have no : ¬wins G A y v j := c.2 _ ⟨q,dy⟩ j (G.ar.lt_succ _)
  have ne : v ≠ w := by rintro rfl; exact no ⟨s,l⟩
  obtain ⟨d,g,p⟩ := first G ne
  have early : M.pred lessIndex d (G.succ j) := by
    rcases triN G d j with a|rfl|a
    · exact G.ar.linear.trans _ _ _ a (G.ar.lt_succ _)
    · exact G.ar.lt_succ _
    exact (no ⟨fun n f => (s n f).trans (g n (G.ar.linear.trans _ _ _ f a)).symm,
      by rwa [g _ a]⟩).elim
  have drop : A.lt (G.col v d) (G.col w d) := by
    rcases h.order.tri _ _ (c.1.1.1 d) (k.1.1.1 d) with f|f|f
    · exact f
    · exact (p f).elim
    exact (c.2 _ k.1 d early ⟨fun j l => (g j l).symm,f⟩).elim
  have after : M.pred lessIndex i d := by
    by_contra n
    exact k.2 _ c.1 d (not_not.mp (mt (G.ar.succ i d).mp n)) ⟨g,drop⟩
  apply m _ (c.1.1.1 d) _ ((t _).mpr (initial G A z D c early))
  rcases h.order.tri _ _ (k.1.1.1 i) (k.1.1.1 d) with f|f|f
  · exact (k.1.1.2.1 _ _ after f).elim
  · rwa [f]
  exact h.order.trans _ _ _ (c.1.1.1 d) (k.1.1.1 d) (k.1.1.1 i) drop f

end
end R5TRClock.Words
